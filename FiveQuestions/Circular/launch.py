"""Generate the angular Taylor data for the one-excursion search (python-flint)."""
from pathlib import Path
from flint import arb as A, acb as C, ctx
from excursions import chart, r
if not __debug__: raise RuntimeError("Run with assertions enabled")
ctx.prec = 224
N = 100
m = 30
def prepare(dest):
    assert (-9*r.real + A(5)/8).exp() < A(15)/100
    assert (-9*r.real + A(1)/8).exp() < A(15)/100 * A(59)/100
    assert (A(59)/100)**(N+1) + A(1)/5**(m+1) < A('1e-20')
    ch = chart(N)[:4]
    fw = [[C(0) for _ in range(4)] for _ in range(N+1)]
    for i in range(4):
        norm = A(0)
        for n in range(1,N+1):
            scale = (-9*n*r.real).exp()
            for j,c in enumerate(ch[i][n].coeffs()):
                norm += abs(c)*(A(15)/100)**n
                d = 2*j-n
                assert (c-ch[i][n][n-j].conjugate()).contains(0)
                if d >= 0: fw[d][i] += c*scale
        assert norm < A(45)/100
    fw[0][0] += 1
    fw[0][2] += A(1)/2
    def pack(z,n):
        # A hexadecimal literal with at most 63 significant binary digits.
        assert abs(z) < 3*(A(8)/5)**n
        if abs(z)<A('1e-32'):return '0'
        e=62-int(float(abs(z)).hex().split('p')[1])
        j=int((z*2**e).mid().floor().unique_fmpz())
        assert 0<=e<=400 and abs(j)<2**64
        assert abs(z-A(j)*A(2)**(-e)) < A(2)**(-60)*(A(8)/5)**n
        return ('-' if j<0 else '')+hex(abs(j))+'p-'+str(e)+'L'
    def at(a):
        theta=A(2*a+1)/16-9*r.imag
        data=[[A(0)]*4 for _ in range(m+1)]
        for d,terms in enumerate(fw):
            z=C(0,d*theta).exp()*(2 if d else 1)
            for n in range(m+1):
                for i in range(4):
                    data[n][i] += (terms[i]*z).real
                z *= C(0,d)/(n+1)
        return '{'+',\n'.join('{'+','.join(pack(v,n) for v in row)+'}' for n,row in enumerate(data))+'}'
    with Path(dest).open('w',encoding='ascii',newline='\n') as f:
        f.write('static const long double launch[51][31][4]={\n')
        for a in range(51): f.write(at(a)+(',\n' if a<50 else '\n'))
        f.write('};\n')
if __name__ == '__main__':
    prepare('launch.h')
