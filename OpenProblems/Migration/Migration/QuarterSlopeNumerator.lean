import Migration.QuarterSlopeFirst
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

private theorem slope_app (l r : List Raw) : slopeNumerator (l++r)=slopeNumerator l+slopeNumerator r := by
  simp only [slopeNumerator,List.map_append,List.sum_append]

private theorem slope_nil : slopeNumerator []=0 := rfl

set_option maxRecDepth 3500
set_option maxHeartbeats 4000000

private theorem slope_angleT4P0 : slopeNumerator angleT4P0=16885576 := by decide +kernel
private theorem slope_angleT4P1 : slopeNumerator angleT4P1=40156800 := by decide +kernel
private theorem slope_angleT4P2 : slopeNumerator angleT4P2=90055788 := by decide +kernel
private theorem slope_angleT4P3 : slopeNumerator angleT4P3=62893804 := by decide +kernel
private theorem slope_angleT4P4 : slopeNumerator angleT4P4=120440972 := by decide +kernel
private theorem slope_angleT4P5 : slopeNumerator angleT4P5=188949522 := by decide +kernel
private theorem slope_angleT4P6 : slopeNumerator angleT4P6=821808096 := by decide +kernel
private theorem slope_angleT4P7 : slopeNumerator angleT4P7=6288899744 := by decide +kernel
private theorem slope_angleT4P8 : slopeNumerator angleT4P8=9948914162 := by decide +kernel
private theorem slope_angleT4P9 : slopeNumerator angleT4P9=21746463644 := by decide +kernel
private theorem slope_angleT4P10 : slopeNumerator angleT4P10=21009762512 := by decide +kernel
private theorem slope_angleT4P11 : slopeNumerator angleT4P11=70238516344 := by decide +kernel
private theorem slope_angleT4P12 : slopeNumerator angleT4P12=38514755296 := by decide +kernel
private theorem slope_angleT4P13 : slopeNumerator angleT4P13=59670417382 := by decide +kernel
private theorem slope_angleT4P14 : slopeNumerator angleT4P14=45907507268 := by decide +kernel
private theorem slope_angleT4P15 : slopeNumerator angleT4P15=17622484458 := by decide +kernel
private theorem slope_angleT4P16 : slopeNumerator angleT4P16=10933840258 := by decide +kernel
private theorem slope_angleT4P17 : slopeNumerator angleT4P17=8325539628 := by decide +kernel
private theorem slope_angleT4P18 : slopeNumerator angleT4P18=6962825424 := by decide +kernel
private theorem slope_angleT4P19 : slopeNumerator angleT4P19=1915696798 := by decide +kernel
private theorem slope_angleT4P20 : slopeNumerator angleT4P20=1303400042 := by decide +kernel
private theorem slope_angleT4P21 : slopeNumerator angleT4P21=247569336 := by decide +kernel
private theorem slope_angleT4P22 : slopeNumerator angleT4P22=68825068 := by decide +kernel
private theorem slope_angleT4P23 : slopeNumerator angleT4P23=18056422 := by decide +kernel
private theorem slope_angleT4P24 : slopeNumerator angleT4P24=3309476 := by decide +kernel
private theorem slope_angleT4P25 : slopeNumerator angleT4P25=1179610 := by decide +kernel
private theorem slope_angleT4P26 : slopeNumerator angleT4P26=491800 := by decide +kernel
private theorem slopeT4 : slopeNumerator angleT4=322069645230 := by
  unfold angleT4
  simp only [slope_app,slope_nil,slope_angleT4P0,slope_angleT4P1,slope_angleT4P2,slope_angleT4P3,slope_angleT4P4,slope_angleT4P5,slope_angleT4P6,slope_angleT4P7,slope_angleT4P8,slope_angleT4P9,slope_angleT4P10,slope_angleT4P11,slope_angleT4P12,slope_angleT4P13,slope_angleT4P14,slope_angleT4P15,slope_angleT4P16,slope_angleT4P17,slope_angleT4P18,slope_angleT4P19,slope_angleT4P20,slope_angleT4P21,slope_angleT4P22,slope_angleT4P23,slope_angleT4P24,slope_angleT4P25,slope_angleT4P26]

private theorem slope_angleT5P0 : slopeNumerator angleT5P0=194050 := by decide +kernel
private theorem slope_angleT5P1 : slopeNumerator angleT5P1=413112 := by decide +kernel
private theorem slope_angleT5P2 : slopeNumerator angleT5P2=859036 := by decide +kernel
private theorem slope_angleT5P3 : slopeNumerator angleT5P3=550784 := by decide +kernel
private theorem slope_angleT5P4 : slopeNumerator angleT5P4=980018 := by decide +kernel
private theorem slope_angleT5P5 : slopeNumerator angleT5P5=1535566 := by decide +kernel
private theorem slope_angleT5P6 : slopeNumerator angleT5P6=6338424 := by decide +kernel
private theorem slope_angleT5P7 : slopeNumerator angleT5P7=50725618 := by decide +kernel
private theorem slope_angleT5P8 : slopeNumerator angleT5P8=100521364 := by decide +kernel
private theorem slope_angleT5P9 : slopeNumerator angleT5P9=308078242 := by decide +kernel
private theorem slope_angleT5P10 : slopeNumerator angleT5P10=376303238 := by decide +kernel
private theorem slope_angleT5P11 : slopeNumerator angleT5P11=1862901186 := by decide +kernel
private theorem slope_angleT5P12 : slopeNumerator angleT5P12=1255839672 := by decide +kernel
private theorem slope_angleT5P13 : slopeNumerator angleT5P13=3083833908 := by decide +kernel
private theorem slope_angleT5P14 : slopeNumerator angleT5P14=2795342526 := by decide +kernel
private theorem slope_angleT5P15 : slopeNumerator angleT5P15=1486351728 := by decide +kernel
private theorem slope_angleT5P16 : slopeNumerator angleT5P16=1165963776 := by decide +kernel
private theorem slope_angleT5P17 : slopeNumerator angleT5P17=1240291178 := by decide +kernel
private theorem slope_angleT5P18 : slopeNumerator angleT5P18=1192248624 := by decide +kernel
private theorem slope_angleT5P19 : slopeNumerator angleT5P19=410105956 := by decide +kernel
private theorem slope_angleT5P20 : slopeNumerator angleT5P20=328373156 := by decide +kernel
private theorem slope_angleT5P21 : slopeNumerator angleT5P21=70616400 := by decide +kernel
private theorem slope_angleT5P22 : slopeNumerator angleT5P22=26850112 := by decide +kernel
private theorem slope_angleT5P23 : slopeNumerator angleT5P23=9503746 := by decide +kernel
private theorem slope_angleT5P24 : slopeNumerator angleT5P24=6579664 := by decide +kernel
private theorem slope_angleT5P25 : slopeNumerator angleT5P25=1354586 := by decide +kernel
private theorem slope_angleT5P26 : slopeNumerator angleT5P26=149388 := by decide +kernel
private theorem slopeT5 : slopeNumerator angleT5=15782805058 := by
  unfold angleT5
  simp only [slope_app,slope_nil,slope_angleT5P0,slope_angleT5P1,slope_angleT5P2,slope_angleT5P3,slope_angleT5P4,slope_angleT5P5,slope_angleT5P6,slope_angleT5P7,slope_angleT5P8,slope_angleT5P9,slope_angleT5P10,slope_angleT5P11,slope_angleT5P12,slope_angleT5P13,slope_angleT5P14,slope_angleT5P15,slope_angleT5P16,slope_angleT5P17,slope_angleT5P18,slope_angleT5P19,slope_angleT5P20,slope_angleT5P21,slope_angleT5P22,slope_angleT5P23,slope_angleT5P24,slope_angleT5P25,slope_angleT5P26]

private theorem slope_angleT6P0 : slopeNumerator angleT6P0=400312 := by decide +kernel
private theorem slope_angleT6P1 : slopeNumerator angleT6P1=885200 := by decide +kernel
private theorem slope_angleT6P2 : slopeNumerator angleT6P2=3993246 := by decide +kernel
private theorem slope_angleT6P3 : slopeNumerator angleT6P3=4419164 := by decide +kernel
private theorem slope_angleT6P4 : slopeNumerator angleT6P4=20743972 := by decide +kernel
private theorem slope_angleT6P5 : slopeNumerator angleT6P5=49494024 := by decide +kernel
private theorem slope_angleT6P6 : slopeNumerator angleT6P6=66322178 := by decide +kernel
private theorem slope_angleT6P7 : slopeNumerator angleT6P7=181590038 := by decide +kernel
private theorem slope_angleT6P8 : slopeNumerator angleT6P8=106932034 := by decide +kernel
private theorem slope_angleT6P9 : slopeNumerator angleT6P9=121015988 := by decide +kernel
private theorem slope_angleT6P10 : slopeNumerator angleT6P10=109008614 := by decide +kernel
private theorem slope_angleT6P11 : slopeNumerator angleT6P11=198787220 := by decide +kernel
private theorem slope_angleT6P12 : slopeNumerator angleT6P12=82084028 := by decide +kernel
private theorem slope_angleT6P13 : slopeNumerator angleT6P13=80689534 := by decide +kernel
private theorem slope_angleT6P14 : slopeNumerator angleT6P14=33721552 := by decide +kernel
private theorem slope_angleT6P15 : slopeNumerator angleT6P15=9480346 := by decide +kernel
private theorem slope_angleT6P16 : slopeNumerator angleT6P16=4597356 := by decide +kernel
private theorem slope_angleT6P17 : slopeNumerator angleT6P17=4205638 := by decide +kernel
private theorem slope_angleT6P18 : slopeNumerator angleT6P18=1711364 := by decide +kernel
private theorem slopeT6 : slopeNumerator angleT6=1080081808 := by
  unfold angleT6
  simp only [slope_app,slope_nil,slope_angleT6P0,slope_angleT6P1,slope_angleT6P2,slope_angleT6P3,slope_angleT6P4,slope_angleT6P5,slope_angleT6P6,slope_angleT6P7,slope_angleT6P8,slope_angleT6P9,slope_angleT6P10,slope_angleT6P11,slope_angleT6P12,slope_angleT6P13,slope_angleT6P14,slope_angleT6P15,slope_angleT6P16,slope_angleT6P17,slope_angleT6P18]

private theorem slope_angleT7P0 : slopeNumerator angleT7P0=752428 := by decide +kernel
private theorem slope_angleT7P1 : slopeNumerator angleT7P1=882940 := by decide +kernel
private theorem slope_angleT7P2 : slopeNumerator angleT7P2=5409030 := by decide +kernel
private theorem slope_angleT7P3 : slopeNumerator angleT7P3=6815658 := by decide +kernel
private theorem slope_angleT7P4 : slopeNumerator angleT7P4=7082334 := by decide +kernel
private theorem slope_angleT7P5 : slopeNumerator angleT7P5=8120212 := by decide +kernel
private theorem slope_angleT7P6 : slopeNumerator angleT7P6=16310700 := by decide +kernel
private theorem slope_angleT7P7 : slopeNumerator angleT7P7=20219214 := by decide +kernel
private theorem slope_angleT7P8 : slopeNumerator angleT7P8=11264894 := by decide +kernel
private theorem slope_angleT7P9 : slopeNumerator angleT7P9=12333260 := by decide +kernel
private theorem slope_angleT7P10 : slopeNumerator angleT7P10=3388930 := by decide +kernel
private theorem slope_angleT7P11 : slopeNumerator angleT7P11=2468016 := by decide +kernel
private theorem slope_angleT7P12 : slopeNumerator angleT7P12=1291980 := by decide +kernel
private theorem slope_angleT7P13 : slopeNumerator angleT7P13=1253702 := by decide +kernel
private theorem slopeT7 : slopeNumerator angleT7=97593298 := by
  unfold angleT7
  simp only [slope_app,slope_nil,slope_angleT7P0,slope_angleT7P1,slope_angleT7P2,slope_angleT7P3,slope_angleT7P4,slope_angleT7P5,slope_angleT7P6,slope_angleT7P7,slope_angleT7P8,slope_angleT7P9,slope_angleT7P10,slope_angleT7P11,slope_angleT7P12,slope_angleT7P13]

private theorem slope_angleT8P0 : slopeNumerator angleT8P0=456176 := by decide +kernel
private theorem slope_angleT8P1 : slopeNumerator angleT8P1=660732 := by decide +kernel
private theorem slope_angleT8P2 : slopeNumerator angleT8P2=1994654 := by decide +kernel
private theorem slope_angleT8P3 : slopeNumerator angleT8P3=1888718 := by decide +kernel
private theorem slope_angleT8P4 : slopeNumerator angleT8P4=1753560 := by decide +kernel
private theorem slope_angleT8P5 : slopeNumerator angleT8P5=1703160 := by decide +kernel
private theorem slope_angleT8P6 : slopeNumerator angleT8P6=825654 := by decide +kernel
private theorem slope_angleT8P7 : slopeNumerator angleT8P7=401072 := by decide +kernel
private theorem slopeT8 : slopeNumerator angleT8=9683726 := by
  unfold angleT8
  simp only [slope_app,slope_nil,slope_angleT8P0,slope_angleT8P1,slope_angleT8P2,slope_angleT8P3,slope_angleT8P4,slope_angleT8P5,slope_angleT8P6,slope_angleT8P7]

private theorem slope_angleT9P0 : slopeNumerator angleT9P0=155236 := by decide +kernel
private theorem slopeT9 : slopeNumerator angleT9=155236 := by
  unfold angleT9
  simp only [slope_app,slope_nil,slope_angleT9P0]

private theorem slope_angleT10P0 : slopeNumerator angleT10P0=492 := by decide +kernel
private theorem slopeT10 : slopeNumerator angleT10=492 := by
  unfold angleT10
  simp only [slope_app,slope_nil,slope_angleT10P0]

theorem slope_numerator : slopeNumerator angle = 160835665077118630956 := by
  simp only [angle,angleBins,List.flatten_cons,List.flatten_nil]
  simp only [slope_app,slope_nil,slopeT0,slopeT1,slopeT2,slopeT3,slopeT4,slopeT5,slopeT6,slopeT7,slopeT8,slopeT9,slopeT10]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.slope_numerator
