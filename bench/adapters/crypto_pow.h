/* Namespace the upstream table wrapper just as for the assembly. */
#define CRYPTO_ALIGN(n) __attribute__((aligned(n)))
#define CRYPTO_SHARED_NAMESPACE(name) nath_##name
#define crypto_pow nath_pow
