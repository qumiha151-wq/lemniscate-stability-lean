import Migration.MomentRawFacts

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem scan_angleT8P0 : count angleT8P0=⟨452201,859457335,1639145633765,3133587358211431,5994,47808287808048,0,859457335,452201,0,0⟩ := by decide +kernel
theorem order_angleT8P0 : Band 0 2027 angleT8P0 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT8P1 : count angleT8P1=⟨600010,1263700304,2662568765356,5612131165923644,6438,63626806379568,0,1263700304,600010,0,0⟩ := by decide +kernel
theorem order_angleT8P1 : Band 2027 2175 angleT8P1 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT8P2 : count angleT8P2=⟨1742976,3977715912,9080686911030,20736931143534780,30342,385786262850768,0,3977715912,1742976,0,0⟩ := by decide +kernel
theorem order_angleT8P2 : Band 2175 2342 angleT8P2 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT8P3 : count angleT8P3=⟨1550209,3709304111,8877322559755,21250020353532851,28248,368474196142272,0,3709304111,1550209,0,0⟩ := by decide +kernel
theorem order_angleT8P3 : Band 2342 2470 angleT8P3 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT8P4 : count angleT8P4=⟨1530411,3891371721,9896465890641,25173292658788125,25980,455571541568160,0,3891371721,1530411,0,0⟩ := by decide +kernel
theorem order_angleT8P4 : Band 2470 2599 angleT8P4 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT8P5 : count angleT8P5=⟨1438724,3819740780,10143052129664,26939028702144572,23526,420208509024144,0,3819740780,1438724,0,0⟩ := by decide +kernel
theorem order_angleT8P5 : Band 2599 2727 angleT8P5 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT8P6 : count angleT8P6=⟨774584,2190763614,6199130103938,17549845411809090,8634,205818502072368,0,2190763614,774584,0,0⟩ := by decide +kernel
theorem order_angleT8P6 : Band 2727 2938 angleT8P6 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT8P7 : count angleT8P7=⟨401072,1238021120,3823442703488,11813975512331264,6336,201451584356352,0,1238021120,401072,0,0⟩ := by decide +kernel
theorem order_angleT8P7 : Band 2938 3698 angleT8P7 :=
  ordered_ok (by decide +kernel)
theorem countT8 : count angleT8 = ⟨8490187,20950074897,52321814697637,132208812306275757,30342,455571541568160,0,20950074897,8490187,0,0⟩ := by
  unfold angleT8
  simp only [count_append, count,scan_angleT8P0,scan_angleT8P1,scan_angleT8P2,scan_angleT8P3,scan_angleT8P4,scan_angleT8P5,scan_angleT8P6,scan_angleT8P7]
  decide +kernel
theorem bandT8 : Band 0 3698 angleT8 := by
  have combined := (Band.join order_angleT8P0 (Band.join order_angleT8P1 (Band.join order_angleT8P2 (Band.join order_angleT8P3 (Band.join order_angleT8P4 (Band.join order_angleT8P5 (Band.join order_angleT8P6 (Band.join order_angleT8P7 (show Band 3698 3698 [] from ⟨by simp,by simp⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
  exact combined

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
