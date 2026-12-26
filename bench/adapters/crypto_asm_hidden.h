#define CRYPTO_SHARED_NAMESPACE(name) nath_##name
#define _CRYPTO_SHARED_NAMESPACE(name) _nath_##name
#ifdef __APPLE__
#define ASM_HIDDEN .private_extern
#else
#define ASM_HIDDEN .hidden
#endif
