import Migration.FourierEarly000Angle

/-! Exact spatial first derivative numerator of the full joint Fourier lift.
Each positive spatial frequency has a second conjugate copy. Time cosines
have total coefficient mass one, including the zero harmonic. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

def slopeNumerator (l : List Raw) : ℕ :=
  (l.map fun a => 2*a.space*(a.re.natAbs+a.im.natAbs)).sum

private theorem slope_app (l r : List Raw) : slopeNumerator (l++r)=slopeNumerator l+slopeNumerator r := by
  simp only [slopeNumerator,List.map_append,List.sum_append]

private theorem slope_nil : slopeNumerator []=0 := rfl

set_option maxRecDepth 3500
set_option maxHeartbeats 4000000

private theorem slope_angleT0P0 : slopeNumerator angleT0P0=63540765192531809742 := by decide +kernel
private theorem slope_angleT0P1 : slopeNumerator angleT0P1=43716480729733706006 := by decide +kernel
private theorem slope_angleT0P2 : slopeNumerator angleT0P2=37196059367664539900 := by decide +kernel
private theorem slope_angleT0P3 : slopeNumerator angleT0P3=16190800638097095234 := by decide +kernel
private theorem slope_angleT0P4 : slopeNumerator angleT0P4=15228462714328624 := by decide +kernel
private theorem slope_angleT0P5 : slopeNumerator angleT0P5=22946626445946862 := by decide +kernel
private theorem slope_angleT0P6 : slopeNumerator angleT0P6=10478603956859836 := by decide +kernel
private theorem slope_angleT0P7 : slopeNumerator angleT0P7=13521589122445204 := by decide +kernel
private theorem slope_angleT0P8 : slopeNumerator angleT0P8=5105557320128834 := by decide +kernel
private theorem slope_angleT0P9 : slopeNumerator angleT0P9=3293006438356706 := by decide +kernel
private theorem slope_angleT0P10 : slopeNumerator angleT0P10=590985975785098 := by decide +kernel
private theorem slope_angleT0P11 : slopeNumerator angleT0P11=430473934706632 := by decide +kernel
private theorem slope_angleT0P12 : slopeNumerator angleT0P12=118443642264100 := by decide +kernel
private theorem slope_angleT0P13 : slopeNumerator angleT0P13=61830818566444 := by decide +kernel
private theorem slope_angleT0P14 : slopeNumerator angleT0P14=22494414270414 := by decide +kernel
private theorem slope_angleT0P15 : slopeNumerator angleT0P15=5228880751244 := by decide +kernel
private theorem slope_angleT0P16 : slopeNumerator angleT0P16=2728833611572 := by decide +kernel
private theorem slope_angleT0P17 : slopeNumerator angleT0P17=523278253350 := by decide +kernel
private theorem slope_angleT0P18 : slopeNumerator angleT0P18=406912956544 := by decide +kernel
private theorem slope_angleT0P19 : slopeNumerator angleT0P19=84344934112 := by decide +kernel
private theorem slope_angleT0P20 : slopeNumerator angleT0P20=49351577490 := by decide +kernel
private theorem slope_angleT0P21 : slopeNumerator angleT0P21=8107108018 := by decide +kernel
private theorem slope_angleT0P22 : slopeNumerator angleT0P22=3939824986 := by decide +kernel
private theorem slope_angleT0P23 : slopeNumerator angleT0P23=727667810 := by decide +kernel
private theorem slope_angleT0P24 : slopeNumerator angleT0P24=444711992 := by decide +kernel
private theorem slope_angleT0P25 : slopeNumerator angleT0P25=111772526 := by decide +kernel
private theorem slope_angleT0P26 : slopeNumerator angleT0P26=42935498 := by decide +kernel
private theorem slope_angleT0P27 : slopeNumerator angleT0P27=11418692 := by decide +kernel
private theorem slope_angleT0P28 : slopeNumerator angleT0P28=1271404 := by decide +kernel
theorem slopeT0 : slopeNumerator angleT0=160715913037799604874 := by
  unfold angleT0
  simp only [slope_app,slope_nil,slope_angleT0P0,slope_angleT0P1,slope_angleT0P2,slope_angleT0P3,slope_angleT0P4,slope_angleT0P5,slope_angleT0P6,slope_angleT0P7,slope_angleT0P8,slope_angleT0P9,slope_angleT0P10,slope_angleT0P11,slope_angleT0P12,slope_angleT0P13,slope_angleT0P14,slope_angleT0P15,slope_angleT0P16,slope_angleT0P17,slope_angleT0P18,slope_angleT0P19,slope_angleT0P20,slope_angleT0P21,slope_angleT0P22,slope_angleT0P23,slope_angleT0P24,slope_angleT0P25,slope_angleT0P26,slope_angleT0P27,slope_angleT0P28]

private theorem slope_angleT1P0 : slopeNumerator angleT1P0=2142687056326144 := by decide +kernel
private theorem slope_angleT1P1 : slopeNumerator angleT1P1=5040582669837056 := by decide +kernel
private theorem slope_angleT1P2 : slopeNumerator angleT1P2=18458261901475476 := by decide +kernel
private theorem slope_angleT1P3 : slopeNumerator angleT1P3=22265868723271008 := by decide +kernel
private theorem slope_angleT1P4 : slopeNumerator angleT1P4=15208936629467230 := by decide +kernel
private theorem slope_angleT1P5 : slopeNumerator angleT1P5=22885011784455214 := by decide +kernel
private theorem slope_angleT1P6 : slopeNumerator angleT1P6=10419327145835116 := by decide +kernel
private theorem slope_angleT1P7 : slopeNumerator angleT1P7=13384566877951982 := by decide +kernel
private theorem slope_angleT1P8 : slopeNumerator angleT1P8=5022183943577536 := by decide +kernel
private theorem slope_angleT1P9 : slopeNumerator angleT1P9=3217682096373244 := by decide +kernel
private theorem slope_angleT1P10 : slopeNumerator angleT1P10=560852983367042 := by decide +kernel
private theorem slope_angleT1P11 : slopeNumerator angleT1P11=382164146347718 := by decide +kernel
private theorem slope_angleT1P12 : slopeNumerator angleT1P12=102253468862944 := by decide +kernel
private theorem slope_angleT1P13 : slopeNumerator angleT1P13=48967434049576 := by decide +kernel
private theorem slope_angleT1P14 : slopeNumerator angleT1P14=16685442066288 := by decide +kernel
private theorem slope_angleT1P15 : slopeNumerator angleT1P15=3973826886456 := by decide +kernel
private theorem slope_angleT1P16 : slopeNumerator angleT1P16=2451761500318 := by decide +kernel
private theorem slope_angleT1P17 : slopeNumerator angleT1P17=626908423338 := by decide +kernel
private theorem slope_angleT1P18 : slopeNumerator angleT1P18=460839151208 := by decide +kernel
private theorem slope_angleT1P19 : slopeNumerator angleT1P19=91095276230 := by decide +kernel
private theorem slope_angleT1P20 : slopeNumerator angleT1P20=51930640302 := by decide +kernel
private theorem slope_angleT1P21 : slopeNumerator angleT1P21=8356828304 := by decide +kernel
private theorem slope_angleT1P22 : slopeNumerator angleT1P22=4807397046 := by decide +kernel
private theorem slope_angleT1P23 : slopeNumerator angleT1P23=908905848 := by decide +kernel
private theorem slope_angleT1P24 : slopeNumerator angleT1P24=642019764 := by decide +kernel
private theorem slope_angleT1P25 : slopeNumerator angleT1P25=151345530 := by decide +kernel
private theorem slope_angleT1P26 : slopeNumerator angleT1P26=59900572 := by decide +kernel
private theorem slope_angleT1P27 : slopeNumerator angleT1P27=14838028 := by decide +kernel
private theorem slope_angleT1P28 : slopeNumerator angleT1P28=2144984 := by decide +kernel
theorem slopeT1 : slopeNumerator angleT1=119163703608521502 := by
  unfold angleT1
  simp only [slope_app,slope_nil,slope_angleT1P0,slope_angleT1P1,slope_angleT1P2,slope_angleT1P3,slope_angleT1P4,slope_angleT1P5,slope_angleT1P6,slope_angleT1P7,slope_angleT1P8,slope_angleT1P9,slope_angleT1P10,slope_angleT1P11,slope_angleT1P12,slope_angleT1P13,slope_angleT1P14,slope_angleT1P15,slope_angleT1P16,slope_angleT1P17,slope_angleT1P18,slope_angleT1P19,slope_angleT1P20,slope_angleT1P21,slope_angleT1P22,slope_angleT1P23,slope_angleT1P24,slope_angleT1P25,slope_angleT1P26,slope_angleT1P27,slope_angleT1P28]

private theorem slope_angleT2P0 : slopeNumerator angleT2P0=1552776012760 := by decide +kernel
private theorem slope_angleT2P1 : slopeNumerator angleT2P1=3854671428424 := by decide +kernel
private theorem slope_angleT2P2 : slopeNumerator angleT2P2=10318043051628 := by decide +kernel
private theorem slope_angleT2P3 : slopeNumerator angleT2P3=13947367821650 := by decide +kernel
private theorem slope_angleT2P4 : slopeNumerator angleT2P4=19715751588828 := by decide +kernel
private theorem slope_angleT2P5 : slopeNumerator angleT2P5=61609765227776 := by decide +kernel
private theorem slope_angleT2P6 : slopeNumerator angleT2P6=59107043160754 := by decide +kernel
private theorem slope_angleT2P7 : slopeNumerator angleT2P7=136049902691472 := by decide +kernel
private theorem slope_angleT2P8 : slopeNumerator angleT2P8=82597058301790 := by decide +kernel
private theorem slope_angleT2P9 : slopeNumerator angleT2P9=76646092453804 := by decide +kernel
private theorem slope_angleT2P10 : slopeNumerator angleT2P10=31587042503434 := by decide +kernel
private theorem slope_angleT2P11 : slopeNumerator angleT2P11=46216618485000 := by decide +kernel
private theorem slope_angleT2P12 : slopeNumerator angleT2P12=15672198669388 := by decide +kernel
private theorem slope_angleT2P13 : slopeNumerator angleT2P13=11847892804736 := by decide +kernel
private theorem slope_angleT2P14 : slopeNumerator angleT2P14=5607745658588 := by decide +kernel
private theorem slope_angleT2P15 : slopeNumerator angleT2P15=1384894058742 := by decide +kernel
private theorem slope_angleT2P16 : slopeNumerator angleT2P16=470989458100 := by decide +kernel
private theorem slope_angleT2P17 : slopeNumerator angleT2P17=85319409926 := by decide +kernel
private theorem slope_angleT2P18 : slopeNumerator angleT2P18=18654172172 := by decide +kernel
private theorem slope_angleT2P19 : slopeNumerator angleT2P19=3133164620 := by decide +kernel
private theorem slope_angleT2P20 : slopeNumerator angleT2P20=3673114198 := by decide +kernel
private theorem slope_angleT2P21 : slopeNumerator angleT2P21=1422369176 := by decide +kernel
private theorem slope_angleT2P22 : slopeNumerator angleT2P22=838579800 := by decide +kernel
private theorem slope_angleT2P23 : slopeNumerator angleT2P23=219482684 := by decide +kernel
private theorem slope_angleT2P24 : slopeNumerator angleT2P24=163556534 := by decide +kernel
private theorem slope_angleT2P25 : slopeNumerator angleT2P25=28876040 := by decide +kernel
private theorem slope_angleT2P26 : slopeNumerator angleT2P26=13070726 := by decide +kernel
private theorem slope_angleT2P27 : slopeNumerator angleT2P27=3296620 := by decide +kernel
private theorem slope_angleT2P28 : slopeNumerator angleT2P28=1217778 := by decide +kernel
theorem slopeT2 : slopeNumerator angleT2=578299323687148 := by
  unfold angleT2
  simp only [slope_app,slope_nil,slope_angleT2P0,slope_angleT2P1,slope_angleT2P2,slope_angleT2P3,slope_angleT2P4,slope_angleT2P5,slope_angleT2P6,slope_angleT2P7,slope_angleT2P8,slope_angleT2P9,slope_angleT2P10,slope_angleT2P11,slope_angleT2P12,slope_angleT2P13,slope_angleT2P14,slope_angleT2P15,slope_angleT2P16,slope_angleT2P17,slope_angleT2P18,slope_angleT2P19,slope_angleT2P20,slope_angleT2P21,slope_angleT2P22,slope_angleT2P23,slope_angleT2P24,slope_angleT2P25,slope_angleT2P26,slope_angleT2P27,slope_angleT2P28]

private theorem slope_angleT3P0 : slopeNumerator angleT3P0=3237621900 := by decide +kernel
private theorem slope_angleT3P1 : slopeNumerator angleT3P1=8018886532 := by decide +kernel
private theorem slope_angleT3P2 : slopeNumerator angleT3P2=20385283944 := by decide +kernel
private theorem slope_angleT3P3 : slopeNumerator angleT3P3=15961885062 := by decide +kernel
private theorem slope_angleT3P4 : slopeNumerator angleT3P4=10275673542 := by decide +kernel
private theorem slope_angleT3P5 : slopeNumerator angleT3P5=69910278708 := by decide +kernel
private theorem slope_angleT3P6 : slopeNumerator angleT3P6=229228216014 := by decide +kernel
private theorem slope_angleT3P7 : slopeNumerator angleT3P7=1000869658634 := by decide +kernel
private theorem slope_angleT3P8 : slopeNumerator angleT3P8=997797169624 := by decide +kernel
private theorem slope_angleT3P9 : slopeNumerator angleT3P9=1428428907792 := by decide +kernel
private theorem slope_angleT3P10 : slopeNumerator angleT3P10=958874888330 := by decide +kernel
private theorem slope_angleT3P11 : slopeNumerator angleT3P11=2140262274644 := by decide +kernel
private theorem slope_angleT3P12 : slopeNumerator angleT3P12=912209371818 := by decide +kernel
private theorem slope_angleT3P13 : slopeNumerator angleT3P13=977172966240 := by decide +kernel
private theorem slope_angleT3P14 : slopeNumerator angleT3P14=592387847304 := by decide +kernel
private theorem slope_angleT3P15 : slopeNumerator angleT3P15=174162623188 := by decide +kernel
private theorem slope_angleT3P16 : slopeNumerator angleT3P16=78252505358 := by decide +kernel
private theorem slope_angleT3P17 : slopeNumerator angleT3P17=41867968050 := by decide +kernel
private theorem slope_angleT3P18 : slopeNumerator angleT3P18=27711943628 := by decide +kernel
private theorem slope_angleT3P19 : slopeNumerator angleT3P19=5993187208 := by decide +kernel
private theorem slope_angleT3P20 : slopeNumerator angleT3P20=3397915188 := by decide +kernel
private theorem slope_angleT3P21 : slopeNumerator angleT3P21=545149096 := by decide +kernel
private theorem slope_angleT3P22 : slopeNumerator angleT3P22=264881224 := by decide +kernel
private theorem slope_angleT3P23 : slopeNumerator angleT3P23=59596776 := by decide +kernel
private theorem slope_angleT3P24 : slopeNumerator angleT3P24=49341616 := by decide +kernel
private theorem slope_angleT3P25 : slopeNumerator angleT3P25=13883936 := by decide +kernel
private theorem slope_angleT3P26 : slopeNumerator angleT3P26=5472734 := by decide +kernel
private theorem slope_angleT3P27 : slopeNumerator angleT3P27=1454494 := by decide +kernel
theorem slopeT3 : slopeNumerator angleT3=9697346852584 := by
  unfold angleT3
  simp only [slope_app,slope_nil,slope_angleT3P0,slope_angleT3P1,slope_angleT3P2,slope_angleT3P3,slope_angleT3P4,slope_angleT3P5,slope_angleT3P6,slope_angleT3P7,slope_angleT3P8,slope_angleT3P9,slope_angleT3P10,slope_angleT3P11,slope_angleT3P12,slope_angleT3P13,slope_angleT3P14,slope_angleT3P15,slope_angleT3P16,slope_angleT3P17,slope_angleT3P18,slope_angleT3P19,slope_angleT3P20,slope_angleT3P21,slope_angleT3P22,slope_angleT3P23,slope_angleT3P24,slope_angleT3P25,slope_angleT3P26,slope_angleT3P27]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
