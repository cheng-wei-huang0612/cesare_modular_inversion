package fastp

import "math/big"

// Only the unused x86 dispatch fields and nil-receiver guard refer to
// these types and function. The inversion units themselves are upstream.
type division struct{}
type division30 struct{}

func farther([384]uint64) {}

const mask30 = 1<<30 - 1

var md *modulus

func Init(prime *big.Int) {
	md = newModulus(prime, big.NewInt(1))
}

// Make one cgo transition per batch. The same entry point handles the
// scalar reference checks, the contiguous stream and the dependent chain.
func Batch(out, in []uint64, count int, chain, stream, arm64 bool) {
	var x, z words
	for i := 0; i < count; i++ {
		if chain && i > 0 {
			x = z
		} else {
			copy(x[:], in[:len(out)])
		}
		if arm64 {
			z = md.inverseByUnits(&x, false)
		} else {
			z = md.inverseGeneric(&x, false)
		}
		copy(out, z[:len(out)])
		if stream {
			in = in[len(out):]
		}
	}
}
