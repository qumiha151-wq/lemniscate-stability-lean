"""Arb enclosure of both supports of the actual exactly closed equiarclength initial curve."""
from certified_angle_input import arb,acb,ctx,here,argparse,json,sha256

def enclose(seed,N=65536):
    ctx.prec=250;D=seed['denominator'];kmax=seed['degree'];cert=seed['closure'];C=cert['center_denominator']
    aa=[arb(t)/D for t in seed['cosine']];bb=[arb(t)/D for t in seed['sine']]
    for (kind,k),n in zip(seed['correction_basis'],cert['center_numerators']):
        (aa if kind=='cos' else bb)[k-1]+=arb(n)/C
    h=arb(1)/200
    v=[acb(0)]*N;v[0]=arb(seed['constant'])*N/D
    for k,(a,b) in enumerate(zip(aa,bb),1):v[k]=N*acb(a,-b)
    phases=acb.dft(v,inverse=True)
    signals=[v.real.sin() for v in phases];del phases
    harmonics=acb.dft(signals);harmonics[0]=0;harmonics[N//2]=0
    for j in range(1,N//2):
        harmonics[j]*=acb(0,-8)/j;harmonics[N-j]*=acb(0,8)/j
    ys=acb.dft(harmonics,inverse=True)
    # Fourier aliasing for the mean-zero periodic primitive of the centre's sine.
    mu=sum((abs(a)+abs(b))*(k*h).sinh() for k,(a,b) in enumerate(zip(aa,bb),1))
    alias=32*(mu-h*(N//2)).exp()/(1-(-h).exp())
    # The mean-zero primitive of the true-centre slope difference has sup norm
    # at most pi/2 times its sup derivative. The two slopes differ by <=32r
    # after their means are removed, and the speed scale is already included.
    r=arb(1)/cert['exact_root_box_radius_denominator'];error=alias+16*arb.pi()*r
    S=sum(k*(abs(a)+abs(b)) for k,(a,b) in enumerate(zip(aa,bb),1))+r*sum(k for _,k in seed['correction_basis'])
    between=8*S*arb.pi()**2/(2*N**2)
    high=(max(y.real.lower() for y in ys)-error,max(y.real.upper() for y in ys)+error+between)
    low=(min(y.real.lower() for y in ys)-error-between,min(y.real.upper() for y in ys)+error)
    def interval(pair):
        scale=10**12
        return [int((pair[0].lower()*scale).floor().unique_fmpz()),int((pair[1].upper()*scale).ceil().unique_fmpz()),scale]
    return dict(grid=N,mean_height='zero in equiarclength',true_initial_maximum=interval(high),true_initial_minimum=interval(low),
                mesh_extremum_error=str(between),primitive_aliasing_error=str(alias),angular_implicit_radius_denominator=cert['exact_root_box_radius_denominator'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('out');p.add_argument('--nodes',type=int,default=65536)
    a=p.parse_args();f=here/(a.source+'.angle.json');d=enclose(json.loads(f.read_bytes()),a.nodes)
    d['input_sha256']=sha256(f.read_bytes()).hexdigest();(here/(a.out+'.json')).write_text(json.dumps(d,indent=2))
    print(d['true_initial_maximum'],d['true_initial_minimum'],flush=True)

