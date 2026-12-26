"""Run a selected proof in one clean process and validate the transcript in memory."""
from collections import deque
import os
import re
import subprocess
import sys
import time

from check_target import check

STAGES = {
    "machine": ("model/machine_code",),
    "arithmetic": ("arithmetic/paired_delta", "arithmetic/prefix", "arithmetic/body_math", "arithmetic/chunks", "arithmetic/result"),
    "control": ("proof/steps",),
    "blocks": ("proof/reduction", "proof/turn"),
    "scalar": ("proof/windows",),
    "loop": ("proof/loop",),
    "safety": ("safety/init", "safety/tail", "safety/iteration", "safety/bounds"),
}
FUNCTIONAL = ("machine", "arithmetic", "control", "blocks", "scalar")
STAGES["functional"] = STAGES["replay"] = tuple(
    path for stage in FUNCTIONAL for path in STAGES[stage]
)

FUNCTIONAL_RESULTS = {
    "TURN_FOLD_N_CORRECT", "TURN_FOLD_SUBROUTINE_N_CORRECT",
    "TURN_FOLD_SUBROUTINE_CORRECT", "TURN_FOLD_REGISTERS",
}
SAFETY_RESULTS = {
    "TURN_FOLD_SAFE", "TURN_FOLD_SUBROUTINE_SAFE",
    "TURN_FOLD_SUBROUTINE_TRACE_N", "TURN_FOLD_TRACE_INDEPENDENT",
}
REQUIRED = {
    "machine": {"extension", "fixed bytes", "length"},
    "arithmetic": {"TF_PIPELINE_INVERSE"},
    "control": {"TURN_FOLD_SUBROUTINE_STEPS"},
    "blocks": {"TF_TURN_UPDATE_N", "TF_PACK_AND_CORRECT_N"},
    "scalar": {"TF_SCALAR_BODY_N", "TF_SCALAR_CLOSING_N"},
    "loop": {"TF_TO_FINAL_N"},
    "functional": FUNCTIONAL_RESULTS,
    "safety": SAFETY_RESULTS,
    "replay": FUNCTIONAL_RESULTS | SAFETY_RESULTS,
}

ERROR = re.compile(r"Exception:|Error:|Error in included file|Parse error|Fatal error:|"
                   r"Stack overflow|Out of memory|Segmentation fault|TF_UNDECODED")
ANSI = re.compile(r"\x1b\[[0-9;?]*[a-zA-Z]")


def script(stage):
    stages = FUNCTIONAL if stage in ("functional", "replay") else (stage,)
    files = list(STAGES[stage]) + ["tools/audit_" + s for s in stages]
    if stage == "functional":
        files.append("tools/audit_functional")
    if stage == "replay":
        files.append("tools/audit_composition")
    ml = [
        "let tf_initial_axioms = axioms();;",
        "use_file_raise_failure := true;;",
        'let () = try',
    ]
    for name in files:
        ml.append(f'  Printf.printf "TF_LOAD {name}\\n%!";')
        ml.append(f'  needs "/work/{name}.ml";')
    ml.extend([
        '  let ax = axioms() in',
        '  if List.length ax <> 3 || List.length tf_initial_axioms <> 3 ||',
        '     not (List.for_all (fun a -> List.exists (fun b -> aconv (concl a) (concl b))',
        '                        tf_initial_axioms) ax) then failwith "axiom check";',
        f'  Printf.printf "TF_REPLAY_PASS {stage} axioms=3 added=0\\n%!";',
        '  Stdlib.exit 0',
        'with e -> Printf.eprintf "TF_REPLAY_FAIL %s\\n%!" (Printexc.to_string e); Stdlib.exit 1;;',
    ])
    return "\n".join(ml) + "\n"


def run(stage):
    check()
    start = time.monotonic()
    errors, passed, recent = [], 0, deque(maxlen=30)
    missing = REQUIRED[stage].copy()
    with subprocess.Popen(["./hol.sh"], env=dict(os.environ, LINE_EDITOR="env"),
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, errors="replace") as hol:
        hol.stdin.write(script(stage))
        hol.stdin.close()
        for line in hol.stdout:
            line = ANSI.sub("", line).strip().removeprefix("# ").strip()
            recent.append(line)
            if ERROR.search(line):
                errors.append(line)
            if line.startswith("TF_CLOSED "):
                missing.discard(line.removeprefix("TF_CLOSED "))
            if line == f"TF_REPLAY_PASS {stage} axioms=3 added=0":
                passed += 1
            if line.startswith(("TF_", "val TF_", "val TURN_FOLD_")):
                print(f"{time.monotonic() - start:7.1f}s {line[:150]}", flush=True)
        status = hol.wait()
    if missing:
        errors.append("Missing closed theorems " + ", ".join(sorted(missing)))
    if status or errors or passed != 1:
        print("\n".join(errors[:5] + list(recent)), file=sys.stderr)
        sys.exit(f"Rejected {stage} replay (exit {status}, {len(errors)} errors, {passed} markers)")


if __name__ == "__main__":
    run(sys.argv[1])
