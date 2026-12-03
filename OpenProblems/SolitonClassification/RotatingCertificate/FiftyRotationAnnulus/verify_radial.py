"""Combine the two signed grids and determine the integer support winding."""
import json
from radial_grid import arb,base,ctx,here,trajectory


def check():
    if not __debug__:
        raise RuntimeError("Use ordinary Python assertion checking.")
    ctx.dps=85
    reports=[json.loads((here/("radial_"+side+".json")).read_bytes()) for side in ("plus","minus")]
    cert=json.loads((base/"certificate.json").read_bytes())
    assert cert["target_turns"] == [-51,50]
    for rep,sign,side in zip(reports,(1,-1),("plus","minus")):
        assert (rep["sign"],rep["points"]) == (sign,4001)
        assert rep["centre_cert_sha256"] == trajectory.digest(base/"certificate.json")
        assert rep["grid_sha256"] == cert["files"][side+".json"]
        dt=arb(rep["half_grid"])
        assert dt < arb(".00371")
        assert arb(rep["minimum_node_radius"])-dt > arb(".373")
        assert arb(rep["maximum_node_radius"])+dt < arb("6.899")
    assert arb(reports[0]["minimum_node_radius"]) < arb(".378")
    assert arb(reports[0]["maximum_node_radius"]) > arb("6.894")
    delta=arb(reports[0]["angle_increment"])-arb(reports[1]["angle_increment"])
    turns=delta/(2*arb.pi())
    assert abs(turns-1) < arb("1e-12")
    assert (9+1/arb(".373"))*arb(".008") < arb.pi()/2
    data=dict(inner_radius=[".373",".378"],outer_radius=["6.894","6.899"],
              support_angle_turns=turns.str(60),support_index=1,centre_winding_at_base=-1,
              signed_tangent_turn_at_base=-51,physical_blocks_at_base=50,
              input_sha256={s:trajectory.digest(here/s) for s in ["radial_plus.json","radial_minus.json","radial_grid.py","verify_radial.py"]},
              profile_certificate_sha256=trajectory.digest(base/"certificate.json"))
    (here/"radial_certificate.json").write_bytes((json.dumps(data,indent=2)+"\n").encode())
    print(json.dumps(data,indent=2))


if __name__ == "__main__":
    check()
