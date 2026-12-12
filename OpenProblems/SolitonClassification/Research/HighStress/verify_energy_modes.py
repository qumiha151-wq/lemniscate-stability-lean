"""Run with python -B verify_energy_modes.py next to verify_inner_modes.py."""
from verify_inner_modes import Ball, Q, one, two, three, delta, oscillator, exp_ball

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def verify():
    k,g,G=oscillator()
    assert 100*k.norm()<85*Q
    H=(three*G).div(4)
    P=one-(one+three*g*g).div(16)
    U=three*(P-one)
    inverse_c=(three*g.coeff(0)).inv()
    W=(three*((one-g*g).div(2)-two*g*inverse_c)).div(4)
    for n in range(60):
        T=W.inv_index()
        T=T-(P*T).coeff(0)-(three*k*(H*W).coeff(0)).div(2*n+1)
        W=P*T+(two*k*H*W-U*T).div(2*n+1)

    # Extract the actual first coefficients in q. Pull their waves back
    # to phi before bounding the remainder in the full weighted norm.
    X=(k*G).div(4)
    R=W
    for j in (-1,1):
        c=(W*exp_ball(-X if j==1 else X)).coeff(j)
        assert 100*(abs(c.a[len(c.a)//2])-c.r)>79*Q
        assert 100*c.norm()<80*Q
        R=R-P*c*Ball(delta(j))*exp_ball(X if j==1 else -X)
    assert 100*R.norm()<6*Q
    print("Certified both energy modes at index 60 and weighted remainder below 0.06")


if __name__=="__main__":
    verify()
