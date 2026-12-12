import Migration.MomentRawFacts

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem scan_angleT3P0 : count angleT3P0=⟨2812910074,207999813638,18424578718156,1818190276195946,142261267,138002049446962,0,207999813638,2812910074,0,0⟩ := by decide +kernel
theorem order_angleT3P0 : Band 0 128 angleT3P0 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P1 : count angleT3P1=⟨6913050261,1338048512899,270236638266819,56629561472502679,178121958,1732535277536875,0,1338048512899,6913050261,0,0⟩ := by decide +kernel
theorem order_angleT3P1 : Band 128 256 angleT3P1 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P2 : count angleT3P2=⟨16885194091,5494574511795,1803964296978505,597290952706079535,334791295,12906648068196784,0,5494574511795,16885194091,0,0⟩ := by decide +kernel
theorem order_angleT3P2 : Band 256 384 angleT3P2 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P3 : count angleT3P3=⟨13060316390,5974461067840,2750320169445140,1273606540694817916,339796458,39521965766606559,0,5974461067840,13060316390,0,0⟩ := by decide +kernel
theorem order_angleT3P3 : Band 384 512 angleT3P3 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P4 : count angleT3P4=⟨8456478705,5085344711493,3066754455281193,1854427047845376981,277839756,72493148679182964,0,5085344711493,8456478705,0,0⟩ := by decide +kernel
theorem order_angleT3P4 : Band 512 640 angleT3P4 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P5 : count angleT3P5=⟨57734118588,41603041680256,30045731584936566,21745175007316846660,1009660392,455576602501903896,0,41603041680256,57734118588,0,0⟩ := by decide +kernel
theorem order_angleT3P5 : Band 640 768 angleT3P5 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P6 : count angleT3P6=⟨198057164309,167576239345221,142058222422888421,120651215712830918397,4098386685,2938204623945151875,0,167576239345221,198057164309,0,0⟩ := by decide +kernel
theorem order_angleT3P6 : Band 768 896 angleT3P6 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P7 : count angleT3P7=⟨887306658811,861530801600047,837555733296118495,815254068328788305503,10326980400,11056056613865326800,0,861530801600047,887306658811,0,0⟩ := by decide +kernel
theorem order_angleT3P7 : Band 896 1024 angleT3P7 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P8 : count angleT3P8=⟨842411058076,918971281706712,1004010642210282886,1098564655365814690164,12142865196,17717152669820846080,0,918971281706712,842411058076,0,0⟩ := by decide +kernel
theorem order_angleT3P8 : Band 1024 1152 angleT3P8 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P9 : count angleT3P9=⟨1214355461526,1467953229141942,1776068567729385840,2150753731255626745098,12372351457,21896589537313970832,0,1467953229141942,1214355461526,0,0⟩ := by decide +kernel
theorem order_angleT3P9 : Band 1152 1280 angleT3P9 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P10 : count angleT3P10=⟨802341979821,1075579019649845,1443169208328895281,1938139145227581205541,11134300640,30688668188738276816,0,1075579019649845,802341979821,0,0⟩ := by decide +kernel
theorem order_angleT3P10 : Band 1280 1408 angleT3P10 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P11 : count angleT3P11=⟨1774103231672,2621218747987150,3874970186512000946,5731557960404306669170,18757113440,64128168333911731712,0,2621218747987150,1774103231672,0,0⟩ := by decide +kernel
theorem order_angleT3P11 : Band 1408 1536 angleT3P11 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P12 : count angleT3P12=⟨821032753700,1294338504789824,2041322910601088258,3220734054777500588660,15623027712,56615956667613315072,0,1294338504789824,821032753700,0,0⟩ := by decide +kernel
theorem order_angleT3P12 : Band 1536 1664 angleT3P12 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P13 : count angleT3P13=⟨835821763469,1450645017136341,2518700779094076281,4374807162755246290677,11981791344,64539189363437289536,0,1450645017136341,835821763469,0,0⟩ := by decide +kernel
theorem order_angleT3P13 : Band 1664 1792 angleT3P13 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P14 : count angleT3P14=⟨509276332245,936201003971433,1721603139496585131,3166990654458131138973,9951959808,57269399507492143104,0,936201003971433,509276332245,0,0⟩ := by decide +kernel
theorem order_angleT3P14 : Band 1792 1920 angleT3P14 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P15 : count angleT3P15=⟨149094436560,294848354799106,583292388469637892,1154315700566296314706,2107299938,15296149989435969792,0,294848354799106,149094436560,0,0⟩ := by decide +kernel
theorem order_angleT3P15 : Band 1920 2048 angleT3P15 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P16 : count angleT3P16=⟨67157084431,140794775391789,295255091744999647,619334445933034098717,1145837568,9842669762176352256,0,140794775391789,67157084431,0,0⟩ := by decide +kernel
theorem order_angleT3P16 : Band 2048 2176 angleT3P16 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P17 : count angleT3P17=⟨37023383036,83032087399202,186262458145889960,417940003254904715690,559806664,6418773022548744320,0,83032087399202,37023383036,0,0⟩ := by decide +kernel
theorem order_angleT3P17 : Band 2176 2304 angleT3P17 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P18 : count angleT3P18=⟨22827605786,53687886522506,126293815138089782,297151731346598629154,504347904,6168472665200787456,0,53687886522506,22827605786,0,0⟩ := by decide +kernel
theorem order_angleT3P18 : Band 2304 2432 angleT3P18 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P19 : count angleT3P19=⟨5094099679,12712555788619,31732041094540087,79225064720998334443,75360384,1185847099010786880,0,12712555788619,5094099679,0,0⟩ := by decide +kernel
theorem order_angleT3P19 : Band 2432 2560 angleT3P19 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P20 : count angleT3P20=⟨2927503826,7639066214110,19936848023393930,52041107360228392414,64345600,1079540029849600000,0,7639066214110,2927503826,0,0⟩ := by decide +kernel
theorem order_angleT3P20 : Band 2560 2688 angleT3P20 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P21 : count angleT3P21=⟨460048129,1259992838637,3451614499533805,9457282315822792221,11254656,218584830110072832,0,1259992838637,460048129,0,0⟩ := by decide +kernel
theorem order_angleT3P21 : Band 2688 2816 angleT3P21 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P22 : count angleT3P22=⟨230368245,660775289537,1895614099150095,5438902372169294765,4336640,96839228918333440,0,660775289537,230368245,0,0⟩ := by decide +kernel
theorem order_angleT3P22 : Band 2816 2944 angleT3P22 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P23 : count angleT3P23=⟨52159611,156305037069,468478977439077,1404384790907012793,1477888,37709861714132992,0,156305037069,52159611,0,0⟩ := by decide +kernel
theorem order_angleT3P23 : Band 2944 3072 angleT3P23 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P24 : count angleT3P24=⟨42045630,131503247602,411346487028126,1286870791365188890,564564,16851499890537312,0,131503247602,42045630,0,0⟩ := by decide +kernel
theorem order_angleT3P24 : Band 3072 3200 angleT3P24 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P25 : count angleT3P25=⟨11906361,38652710563,125496720840393,407508467502127627,284800,9332326400000000,0,38652710563,11906361,0,0⟩ := by decide +kernel
theorem order_angleT3P25 : Band 3200 3328 angleT3P25 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P26 : count angleT3P26=⟨4630955,15666978985,53008763792879,179373354284317369,59922,2210689180477458,0,15666978985,4630955,0,0⟩ := by decide +kernel
theorem order_angleT3P26 : Band 3328 3456 angleT3P26 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT3P27 : count angleT3P27=⟨1258884,4402538022,15397665923178,53856885055795482,27712,1151864835964928,0,4402538022,1258884,0,0⟩ := by decide +kernel
theorem order_angleT3P27 : Band 3456 3698 angleT3P27 :=
  ordered_ok (by decide +kernel)
theorem countT3 : count angleT3 = ⟨8275495002871,11448699340382183,16646608421245206769,25281217827745305386171,18757113440,64539189363437289536,0,11448699340382183,8275495002871,0,0⟩ := by
  unfold angleT3
  simp only [count_append, count,scan_angleT3P0,scan_angleT3P1,scan_angleT3P2,scan_angleT3P3,scan_angleT3P4,scan_angleT3P5,scan_angleT3P6,scan_angleT3P7,scan_angleT3P8,scan_angleT3P9,scan_angleT3P10,scan_angleT3P11,scan_angleT3P12,scan_angleT3P13,scan_angleT3P14,scan_angleT3P15,scan_angleT3P16,scan_angleT3P17,scan_angleT3P18,scan_angleT3P19,scan_angleT3P20,scan_angleT3P21,scan_angleT3P22,scan_angleT3P23,scan_angleT3P24,scan_angleT3P25,scan_angleT3P26,scan_angleT3P27]
  decide +kernel
theorem bandT3 : Band 0 3698 angleT3 := by
  have combined := (Band.join order_angleT3P0 (Band.join order_angleT3P1 (Band.join order_angleT3P2 (Band.join order_angleT3P3 (Band.join order_angleT3P4 (Band.join order_angleT3P5 (Band.join order_angleT3P6 (Band.join order_angleT3P7 (Band.join order_angleT3P8 (Band.join order_angleT3P9 (Band.join order_angleT3P10 (Band.join order_angleT3P11 (Band.join order_angleT3P12 (Band.join order_angleT3P13 (Band.join order_angleT3P14 (Band.join order_angleT3P15 (Band.join order_angleT3P16 (Band.join order_angleT3P17 (Band.join order_angleT3P18 (Band.join order_angleT3P19 (Band.join order_angleT3P20 (Band.join order_angleT3P21 (Band.join order_angleT3P22 (Band.join order_angleT3P23 (Band.join order_angleT3P24 (Band.join order_angleT3P25 (Band.join order_angleT3P26 (Band.join order_angleT3P27 (show Band 3698 3698 [] from ⟨by simp,by simp⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
  exact combined

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
