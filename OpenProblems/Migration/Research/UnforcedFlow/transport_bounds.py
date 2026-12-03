"""Transport certified logarithmic norms and scalar enclosures to a stitched Radau path."""
from trajectory import np,here,json,argparse
from fractions import Fraction as Q
from math import sqrt,ceil
from functools import lru_cache
G=1.000000001;U=2**-52
def up(x):return G*float(x)+1e-190
def wiener(cap,k,j):return up(2*np.sum(cap*k**j))
def ltwo(cap,k,j):return up(sqrt(2*np.sum((cap*k**j)**2)))
@lru_cache(None)
def remap(p,a,b):
    mid=a+b-1;width=b-a
    rows=[[Q(1)]+[Q(0)]*p]
    if p:rows.append([mid,width]+[Q(0)]*(p-1))
    for j in range(2,p+1):
        prev=rows[-1];c=[2*mid*z-v for z,v in zip(prev,rows[-2])]
        c[1]+=2*width*prev[0]
        for l in range(1,p):
            c[l-1]+=width*prev[l];c[l+1]+=width*prev[l]
        assert prev[-1]==0
        rows.append(c)
    arr=np.array([[float(q) for q in v] for v in rows])
    assert all(Q.from_float(float(arr[i,j]))==rows[i][j] for i in range(p+1) for j in range(p+1))
    return arr
def run(tag,base,oldric,out):
    new=json.loads((here/(tag+'.json')).read_bytes());meta=json.loads((here/(base+'.json')).read_bytes());old=np.load(here/(base+'.npz'));D=meta['spatial_scale']
    lam=json.loads((here/(oldric+'.json')).read_bytes())['rows'];rows=[];ell=0.;Cdiff=0.;times=meta['knots'];T=meta['time_scale']
    for i,rec in enumerate(new['rows']):
        oldc=(old['r'+str(i)]+1j*old['i'+str(i)])/D;world=np.load(here/(tag+'_slabs')/('s%03d.npz'%i))
        root=lam[i]['root_num']/lam[i]['root_den'];margin=.025-lam[i]['error_upper_num']/lam[i]['error_den'];sc=old['s'+str(i)]
        for item in rec['sub']:
            j=str(item['sub']);a,b=Q(*item['begin']),Q(*item['end']);h=float(Q(times[i+1]-times[i],T)*(b-a))
            trans=remap(len(oldc)-1,a,b);oldsub=trans.T@oldc
            eold=(abs(trans).T@(abs(oldc.real)+abs(oldc.imag)))*((50*len(trans))*U)+1e-190
            l,r,tail=world['left'+j],world['right'+j],world['tail'+j];newc=np.concatenate([np.zeros_like(tail[:2]),tail],axis=0)
            newc[0]=(l+r)*.5-tail[::2].sum(axis=0);newc[1]=(r-l)*.5-tail[1::2].sum(axis=0)
            enew=(abs(l.real)+abs(l.imag)+abs(r.real)+abs(r.imag)+np.sum(abs(tail.real)+abs(tail.imag),axis=0))*(50*len(newc)*U)+1e-190
            M=max(newc.shape[1],oldsub.shape[1]);p=max(len(newc),len(oldsub))
            big=np.zeros((p,M),complex);big[:len(newc),:newc.shape[1]]=newc;big[:len(oldsub),:oldsub.shape[1]]-=oldsub
            delta=np.sum(abs(big.real)+abs(big.imag),axis=0);delta[:oldsub.shape[1]]+=np.sum(eold,axis=0);delta[:len(l)]+=2*enew;delta=delta*G+1e-190
            cap=np.zeros(M);cap[:oldsub.shape[1]]=np.sum(abs(oldsub.real)+abs(oldsub.imag)+eold,axis=0)*G+1e-190
            k=np.arange(M,dtype=float);V,W,J=[wiener(cap,k,power) for power in (1,2,3)];d0,dV,dW,dJ=[wiener(delta,k,power) for power in range(4)]
            v,w,j0=V/root,W/root**2,J/root**3;dv,dw,dj=dV/root,dW/root**2,dJ/root**3
            loss=up(max(3*(2*w+dw)*dw+3.5*((v+dv)*dj+j0*dv)+5*(v+dv)**3*dv,2.5*(2*v+dv)*dv))
            lV,lW=[ltwo(cap,k,power) for power in (1,2)];d2,dVl,dWl=[ltwo(delta,k,power) for power in range(3)]
            dl=up((2*lW+dWl)*dWl+2*(V+dV)**2*(lV+dVl)*dVl)
            # Exact ideal radius for the old path is within its certified stored scalar envelope.
            subt=trans.T@sc;num=1000*U*np.sum(abs(sc),axis=0)
            sl=float(subt[0,0]-np.sum(abs(subt[1:,0]))-num[0]-4.402e-9);sh=float(subt[0,0]+np.sum(abs(subt[1:,0]))+num[0]+4.402e-9)
            oldCvar=up(2*np.sum(np.arange(len(subt))*abs(subt[:,1]))+num[1])
            at=up(ell+h*dl);rlo=float(8*np.exp(sl-at))/G;rhi=up(8*np.exp(sh+at))
            # U = D(H)-vw. The normalized periodic primitive has L2 operator norm one.
            dH=up((2*W+dW)*dWl+2*(V+dV)**3*dVl)
            dU=up(dH+(V+dV)*dWl+lW*dV)
            Uold=up(W*lW+.5*V**3*lV+V*lW)
            # The center residual uses the stored old log scale. In the
            # continuously integrated old gauge its variation gains exp(4.402e-9).
            Cdiff=up(Cdiff+rhi*h*(dU+Uold*d2)+up(np.expm1(at))*1.000000005*(oldCvar+7.166e-9))
            rows.append(dict(i=i,j=int(j),loss=loss,margin=margin,new_margin_lower=(margin-loss)/G,log_scale_difference=at,
                             exact_new_rho_lower=rlo,exact_new_rho_upper=rhi,center_diff=Cdiff,angular_L2_difference=d2,
                             normal_vw_bounds=[V+dV,W+dW,J+dJ],h=h))
            ell=at
    info=dict(base=base,base_riccati=oldric,new_path=tag,all_pass=all(z['new_margin_lower']>0 for z in rows),min_margin=min(z['new_margin_lower'] for z in rows),
              max_loss=max(z['loss'] for z in rows),ideal_log_scale_difference_upper=ell,ideal_vertical_center_difference_upper=Cdiff,rows=rows)
    (here/(out+'.json')).write_text(json.dumps(info,indent=2));print({k:v for k,v in info.items() if k!='rows'},flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('base');p.add_argument('oldric');p.add_argument('out');a=p.parse_args();run(a.tag,a.base,a.oldric,a.out)

