package main

import "C"

import (
	"math/big"
	"runtime"
	"unsafe"

	"inversion.example/bench/fastp"
)

var width int

//export fastp_go_init
func fastp_go_init(prime *uint64, size C.int) {
	runtime.GOMAXPROCS(1)
	width = int(size)
	fastp.Init(new(big.Int).SetBits(unsafe.Slice((*big.Word)(unsafe.Pointer(prime)), width)))
}

//export fastp_go_batch
func fastp_go_batch(out, in *uint64, count, chain, stream, arm64 C.int) {
	n := width
	if stream != 0 {
		n *= int(count)
	}
	fastp.Batch(unsafe.Slice(out, width), unsafe.Slice(in, n), int(count), chain != 0, stream != 0, arm64 != 0)
}

func main() {}
