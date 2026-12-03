#include "dd_spectral.c"

EXPORT void dd_combine(int nk, const zz *first, const zz *second, zz *out) {
    for (int k=0;k<nk;k++)
        out[k]=zadd(first[k],second[k]);
}
