"""Combine the two-layer terminal tube with the certified old and Radau endpoint heights."""
from geometric_load import here,read,json,Q,arb,ctx,np
from unforced_tube import interval_widths
from hashlib import sha256
from endpoint_shape import section as extrema
import argparse

def ratio(q):
    return arb(q[0])/q[1]

def down(a):
    return int((a.lower()*10**18).floor().unique_fmpz())

def high(a):
    return int((a.upper()*10**18).ceil().unique_fmpz())

def run(tag,section):
    ctx.prec=160
    ref=read(tag+'_geometry');tube=read(tag+'_unforced_tube')
    assert tube['all_454_pass'] and len(ref['rows'])==len(tube['rows'])==454
    raw=json.loads(section.read_bytes());v={k:ratio(q) for k,q in raw['inputs'].items()}
    with np.load(here/'radau_tight_slabs/s226.npz') as last:
        f=last['right1']
        assert len(f)==len(raw['fourier'])
        for z,(x,y) in zip(f,raw['fourier']):
            assert Q.from_float(float(z.real))==Q(*x) and Q.from_float(float(z.imag))==Q(*y)
    final=ref['rows'][-1];actual=tube['rows'][-1]
    # Accept either published frozen section. The in-scope transfer run
    # explicitly allows for the stored/continuous old log-scale discrepancy.
    v['center_diff']=max(v['center_diff'].upper(),arb(read('transport_complete')['ideal_vertical_center_difference_upper']).upper())
    M=v['old_center_polynomial'];b=v['old_center_error']
    old_height_displacement=max(abs(v['old_min_lower']-M).upper(),abs(v['old_min_upper']-M).upper())+b
    radau_height=v['old_min_lower']-v['center_diff']-v['log_scale_difference'].expm1()*old_height_displacement-2*v['exact_new_rho_upper']*v['angular_L2_difference']
    ell=arb(final['scalar_log_difference']);absolute_center=arb(final['vertical_center_difference'])
    final_height_cost=absolute_center+2*v['exact_new_rho_upper']*ell.expm1()+2*arb(final['rho_high'])*arb(final['angle_W_difference'])
    final_height=radau_height-final_height_cost
    root_cost=16*arb(ref['initial_angular_root_difference']);initial=v['initial_max_upper']+root_cost
    # Independently enclose the two realized height profiles on their full circles.
    first_profile=extrema(tag,0,'left0');last_profile=extrema(tag,226,'right1')
    direct_initial=8*first_profile[3]
    center_error=b+v['center_diff']+absolute_center
    direct_last=M-center_error+min(arb(final['rho_low'])*last_profile[0],arb(final['rho_high'])*last_profile[0])
    initial=min(initial.upper(),direct_initial.upper());final_height=max(final_height.lower(),direct_last.lower())
    reference_gap=final_height-initial;true_cost=arb(actual['derivative_path_upper'][0])
    genuine_gap=reference_gap-true_cost
    low=arb(0);top=arb(0)
    for h,z in zip(interval_widths(),ref['rows']):
        dt=arb(h.numerator)/h.denominator
        low+=dt*arb(z['rho_low'])**4;top+=dt*arb(z['rho_high'])**4
    report=dict(denominator=10**18,all_454_pass=True,initial_center_y=0,initial_radius=8,
        section_sha256=sha256(section.read_bytes()).hexdigest(),first_height_upper=high(initial),
        first_height_transfer_upper=high(root_cost),last_reference_height_lower=down(final_height),
        old_radau_last_height_lower=down(radau_height),last_reference_gap_lower=down(reference_gap),
        direct_first_height_enclosure=[down(8*first_profile[2]),high(direct_initial)],
        direct_last_height_lower=down(direct_last),
        last_reference_transfer_cost_upper=high(final_height_cost),
        last_center_enclosure=[down(M-center_error),high(M+center_error)],
        last_logscale_difference_upper=high(ell),
        last_radius_enclosure=[down(arb(final['rho_low'])),high(arb(final['rho_high']))],
        physical_time=[down(low),high(top)],true_endpoint_position_error_upper=high(true_cost),
        true_gap_lower=down(genuine_gap),true_terminal_normal_length_upper=high(arb(actual['physical_L2_path_upper'])*(2*arb.pi()).sqrt()))
    assert genuine_gap>0
    (here/(tag+'_endpoint.json')).write_text(json.dumps(report,indent=2))
    print(report)
if __name__=='__main__':
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('--section',type=Path,
        default=here.parent/'migration_height_transport/terminal_section.json')
    a=p.parse_args();run(a.tag,a.section)
