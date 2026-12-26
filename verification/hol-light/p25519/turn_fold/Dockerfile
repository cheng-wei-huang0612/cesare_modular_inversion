# Rebuild from public sources. Runtime replay has no network access.
FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends \
    build-essential ca-certificates curl git libgmp-dev libpcre2-dev m4 \
    opam perl pkg-config python3 unzip bubblewrap rsync && \
    rm -rf /var/lib/apt/lists/* && useradd --create-home --shell /bin/bash opam
ARG S2N=cba3956c7a20d22f08ef6f49fe162e9d7c07867c
RUN git init /opt/s2n-bignum && cd /opt/s2n-bignum && \
    git fetch --depth=1 https://github.com/awslabs/s2n-bignum.git "$S2N" && \
    git checkout --detach FETCH_HEAD && test "$(git rev-parse HEAD)" = "$S2N"
USER opam
ENV HOME=/home/opam
WORKDIR /home/opam
RUN opam init --bare --disable-sandboxing -y && \
    opam switch create hol 5.4.1 -y && \
    opam install --switch=hol -y ocamlfind.1.9.8 camlp5.8.05.02 \
      camlp-streams.5.0.1 num.1.6 zarith.1.14 ocamlgraph.2.2.0
ENV PATH=/home/opam/.opam/hol/bin:$PATH
ENV CAML_LD_LIBRARY_PATH=/home/opam/.opam/hol/lib/stublibs:/home/opam/.opam/hol/lib/ocaml/stublibs
ARG HOL=924faf0c3471a04174ffdeb8576ce7cabcb92d64
RUN git init hol-light && cd hol-light && \
    git fetch --depth=1 https://github.com/jrh13/hol-light.git "$HOL" && \
    git checkout --detach FETCH_HEAD && test "$(git rev-parse HEAD)" = "$HOL" && \
    make HOLLIGHT_USE_MODULE=1
WORKDIR /home/opam/hol-light
