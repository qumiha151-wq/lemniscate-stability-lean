import Migration.MomentRawFacts

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem scan_angleT7P0 : count angleT7P0=⟨607620,911420058,1369773729054,2059561800770214,9180,32878876860000,0,911420058,607620,0,0⟩ := by decide +kernel
theorem order_angleT7P0 : Band 0 1548 angleT7P0 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P1 : count angleT7P1=⟨802115,1287523833,2067891290999,3323192671349457,13392,62822006241408,0,1287523833,802115,0,0⟩ := by decide +kernel
theorem order_angleT7P1 : Band 1548 1676 angleT7P1 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P2 : count angleT7P2=⟨4545996,7978923612,14009145525072,24605346957901140,77486,453406354157488,0,7978923612,4545996,0,0⟩ := by decide +kernel
theorem order_angleT7P2 : Band 1676 1804 angleT7P2 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P3 : count angleT7P3=⟨5929086,11038224900,20557998014034,38303018298136884,77572,455422610545408,0,11038224900,5929086,0,0⟩ := by decide +kernel
theorem order_angleT7P3 : Band 1804 1932 angleT7P3 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P4 : count angleT7P4=⟨5933166,11872864016,23767169353428,47593941025201892,90552,789285561349824,0,11872864016,5933166,0,0⟩ := by decide +kernel
theorem order_angleT7P4 : Band 1932 2060 angleT7P4 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P5 : count angleT7P5=⟨7046955,14916968289,31585071051747,66896863739937321,95220,844576928460000,0,14916968289,7046955,0,0⟩ := by decide +kernel
theorem order_angleT7P5 : Band 2060 2188 angleT7P5 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P6 : count angleT7P6=⟨14344985,32469807285,73512125808023,166470499642933521,282308,3497947195432352,0,32469807285,14344985,0,0⟩ := by decide +kernel
theorem order_angleT7P6 : Band 2188 2316 angleT7P6 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P7 : count angleT7P7=⟨16594649,39332111129,93244249486745,221102076397365209,284868,3583370669432832,0,39332111129,16594649,0,0⟩ := by decide +kernel
theorem order_angleT7P7 : Band 2316 2444 angleT7P7 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P8 : count angleT7P8=⟨9763137,24546427133,61727053646325,155256847363890749,161784,2739811139186688,0,24546427133,9763137,0,0⟩ := by decide +kernel
theorem order_angleT7P8 : Band 2444 2572 angleT7P8 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P9 : count angleT7P9=⟨10390086,27314436772,71820155840634,188878102996927468,170412,2933383786883616,0,27314436772,10390086,0,0⟩ := by decide +kernel
theorem order_angleT7P9 : Band 2572 2700 angleT7P9 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P10 : count angleT7P10=⟨2968477,8153013999,22396484134279,61534589535824475,62100,1222314300000000,0,8153013999,2968477,0,0⟩ := by decide +kernel
theorem order_angleT7P10 : Band 2700 2828 angleT7P10 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P11 : count angleT7P11=⟨2132147,6152490101,17756030498615,51250973005466693,28920,699508755048960,0,6152490101,2132147,0,0⟩ := by decide +kernel
theorem order_angleT7P11 : Band 2828 2956 angleT7P11 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P12 : count angleT7P12=⟨1115187,3380032253,10246297930497,31066033891589657,15440,454652068167680,0,3380032253,1115187,0,0⟩ := by decide +kernel
theorem order_angleT7P12 : Band 2956 3090 angleT7P12 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT7P13 : count angleT7P13=⟨1111747,3501995873,11033269690987,34767407268834617,15840,503628960890880,0,3501995873,1111747,0,0⟩ := by decide +kernel
theorem order_angleT7P13 : Band 3090 3698 angleT7P13 :=
  ordered_ok (by decide +kernel)
theorem countT7 : count angleT7 = ⟨83285353,192856239253,455092716000439,1093108454596129297,284868,3583370669432832,0,192856239253,83285353,0,0⟩ := by
  unfold angleT7
  simp only [count_append, count,scan_angleT7P0,scan_angleT7P1,scan_angleT7P2,scan_angleT7P3,scan_angleT7P4,scan_angleT7P5,scan_angleT7P6,scan_angleT7P7,scan_angleT7P8,scan_angleT7P9,scan_angleT7P10,scan_angleT7P11,scan_angleT7P12,scan_angleT7P13]
  decide +kernel
theorem bandT7 : Band 0 3698 angleT7 := by
  have combined := (Band.join order_angleT7P0 (Band.join order_angleT7P1 (Band.join order_angleT7P2 (Band.join order_angleT7P3 (Band.join order_angleT7P4 (Band.join order_angleT7P5 (Band.join order_angleT7P6 (Band.join order_angleT7P7 (Band.join order_angleT7P8 (Band.join order_angleT7P9 (Band.join order_angleT7P10 (Band.join order_angleT7P11 (Band.join order_angleT7P12 (Band.join order_angleT7P13 (show Band 3698 3698 [] from ⟨by simp,by simp⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
  exact combined

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
