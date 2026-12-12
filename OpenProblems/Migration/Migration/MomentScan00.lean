import Migration.MomentRawFacts

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem scan_angleT0P0 : count angleT0P0=⟨56476111079248507115,3451476581384125852819,278398241406706888089029,26022959459761196099646151,4060781160501141180,1415275717244705679768401,98146611963902406441807954732843592789422,0,3776227037924272,1605147,115414⟩ := by decide +kernel
theorem order_angleT0P0 : Band 0 128 angleT0P0 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P1 : count angleT0P1=⟨37182831136955935617,6970169490381237084479,1359949762218704475578871,275417192909008948405114451,838652622549649710,8239927629492896192729883,221188932588777620908396655104389576523950,0,3733859319168748,1056813,23835⟩ := by decide +kernel
theorem order_angleT0P1 : Band 128 256 angleT0P1 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P2 : count angleT0P2=⟨30660363492730294283,10069668677660283079289,3357705712520748346136825,1134977147263581287702933933,636949774740656916,30466675257011988482678652,542980967262161970036689686474028662275292,0,3711687306202513,871421,18103⟩ := by decide +kernel
theorem order_angleT0P2 : Band 256 384 angleT0P2 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P3 : count angleT0P3=⟨13866574044011045703,5898926785232395475269,2526180024766581108499143,1089392909445192283088936437,418572702642266002,24638808735310299804881738,211456956529507780167615006898623283171634,0,4679533425007953,394085,11897⟩ := by decide +kernel
theorem order_angleT0P3 : Band 384 512 angleT0P3 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P4 : count angleT0P4=⟨13077385208833587,7655890181404457827,4502033908258992805563,2658860149163426678198107,249886181506419,65199582556565925486861,256036086307392380278377727331095068,0,13077385208833587,0,0⟩ := by decide +kernel
theorem order_angleT0P4 : Band 512 640 angleT0P4 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P5 : count angleT0P5=⟨19145733176684133,13320494991151248365,9293570655407552028549,6502221476883152043165437,270013286968068,74698913820872684116744,652124843427757530640771652419945070,0,19145733176684133,0,0⟩ := by decide +kernel
theorem order_angleT0P5 : Band 640 768 angleT0P5 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P6 : count angleT0P6=⟨8876053662033052,7388936722060481964,6164083318526676840760,5153153640732548989535652,112501483069000,77134879877462054051250,195827914694784085805850715634226080,0,8876053662033052,0,0⟩ := by decide +kernel
theorem order_angleT0P6 : Band 768 896 angleT0P6 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P7 : count angleT0P7=⟨11846482312987339,11374661626490048823,10936910240397397182463,10530625388634596886509727,118787426971171,107193924864377257447962,447778275030396916272559884416153692,0,11846482312987339,0,0⟩ := by decide +kernel
theorem order_angleT0P7 : Band 896 1024 angleT0P7 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P8 : count angleT0P8=⟨4264042366371197,4591838812200417593,4952492253088102374545,5349816839916013561912217,84153415759600,90624024493240493750000,91454333587586404246925615544679478,0,4264042366371197,0,0⟩ := by decide +kernel
theorem order_angleT0P8 : Band 1024 1152 angleT0P8 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P9 : count angleT0P9=⟨2806518860325645,3371500319427258669,4053329785144941913779,4876832379026725233554697,34042215250944,55246783862151415305863,42691227970041520091467153315918766,0,2806518860325645,0,0⟩ := by decide +kernel
theorem order_angleT0P9 : Band 1152 1280 angleT0P9 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P10 : count angleT0P10=⟨504786169791194,671184305000681658,893148996494804266970,1189482174358353357168210,8980507697931,18877665165298330716171,1789634429439407406438429540553986,0,504786169791194,0,0⟩ := by decide +kernel
theorem order_angleT0P10 : Band 1280 1408 angleT0P10 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P11 : count angleT0P11=⟨357805609238316,526249343058117932,774437385825530751876,1140331175080872627475604,3628354433664,11450359325162144520000,943558410186433642317222889373308,0,357805609238316,0,0⟩ := by decide +kernel
theorem order_angleT0P11 : Band 1408 1536 angleT0P11 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P12 : count angleT0P12=⟨104480308652801,164283956572088795,258412580113292123687,406623859969452732108095,2395537681920,8681137875153605099520,141096906695730989821746468736392,0,104480308652801,0,0⟩ := by decide +kernel
theorem order_angleT0P12 : Band 1536 1664 angleT0P12 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P13 : count angleT0P13=⟨53278473554308,92224827793727736,159704467482678535660,276667913882201790407064,726958103248,3857269852854352507680,34228003489210306154391047073324,0,53278473554308,0,0⟩ := by decide +kernel
theorem order_angleT0P13 : Band 1664 1792 angleT0P13 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P14 : count angleT0P14=⟨19202996628778,35115321642971822,64228865158338922738,117508998704572152404942,482318541824,2775543088446294720512,6530425240937726280815466453630,0,19202996628778,0,0⟩ := by decide +kernel
theorem order_angleT0P14 : Band 1792 1920 angleT0P14 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P15 : count angleT0P15=⟨4622163205886,9190104476621408,18277804212873129794,36362659143630845568464,66972786300,517195184214254265856,397638667931703577798417917288,0,4622163205886,0,0⟩ := by decide +kernel
theorem order_angleT0P15 : Band 1920 2048 angleT0P15 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P16 : count angleT0P16=⟨2233540197613,4671741642292901,9773827308148708531,20452771113949962464129,52434933760,450412651334252625920,109198503922066785599469263580,0,2233540197613,0,0⟩ := by decide +kernel
theorem order_angleT0P16 : Band 2048 2176 angleT0P16 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P17 : count angleT0P17=⟨455154288722,1023722158396572,2303053020355991000,5182312179369705463440,8235867354,95495527508073851488,6043327845690374394250191494,0,455154288722,0,0⟩ := by decide +kernel
theorem order_angleT0P17 : Band 2176 2304 angleT0P17 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P18 : count angleT0P18=⟨336604839885,791627364531759,1862132102902056279,4381168881769022184651,7477415424,91453205780140916736,3511341325836916907395990172,0,336604839885,0,0⟩ := by decide +kernel
theorem order_angleT0P18 : Band 2304 2432 angleT0P18 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P19 : count angleT0P19=⟨71751083839,179111937676851,447219387610152805,1116905512805343760047,1072930304,17317350085230560000,135749111566644931531966020,0,71751083839,0,0⟩ := by decide +kernel
theorem order_angleT0P19 : Band 2432 2560 angleT0P19 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P20 : count angleT0P20=⟨42538619080,111010958707664,289748964826160740,756400631414247785144,948226560,15908601814056960000,76581125250810119251598790,0,42538619080,0,0⟩ := by decide +kernel
theorem order_angleT0P20 : Band 2560 2688 angleT0P20 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P21 : count angleT0P21=⟨6887439111,18872152473405,51722087316628191,141782293253764578789,166578048,3235232984655200256,1502586978165156190017138,0,6887439111,0,0⟩ := by decide +kernel
theorem order_angleT0P21 : Band 2688 2816 angleT0P21 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P22 : count angleT0P22=⟨3428749232,9830141143234,28186934766016922,80835156991834977958,68026112,1519055359078039552,542035209994235067422142,0,3428749232,0,0⟩ := by decide +kernel
theorem order_angleT0P22 : Band 2816 2944 angleT0P22 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P23 : count angleT0P23=⟨643179294,1923800169994,5755168267890234,17219747621602747786,20584448,525233771125932032,20590252715763512494066,0,643179294,0,0⟩ := by decide +kernel
theorem order_angleT0P23 : Band 2944 3072 angleT0P23 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P24 : count angleT0P24=⟨377648442,1180813657302,3692581835364570,11548727507940772326,5074700,151219547667431424,5603211157463390083344,0,377648442,0,0⟩ := by decide +kernel
theorem order_angleT0P24 : Band 3072 3200 angleT0P24 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P25 : count angleT0P25=⟨95503627,309913576505,1005800486947753,3264629692364129141,2403200,78748057600000000,464319204015231373238,0,95503627,0,0⟩ := by decide +kernel
theorem order_angleT0P25 : Band 3200 3328 angleT0P25 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P26 : count angleT0P26=⟨36348711,122975604497,416098738449477,1408060879757313509,429441,15843272460088449,54319852298833330422,0,36348711,0,0⟩ := by decide +kernel
theorem order_angleT0P26 : Band 3328 3456 angleT0P26 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P27 : count angleT0P27=⟨9719336,34007818174,119003296589462,416464023004593058,217728,8987429251842048,5559246966382291556,0,9719336,0,0⟩ := by decide +kernel
theorem order_angleT0P27 : Band 3456 3584 angleT0P27 :=
  ordered_ok (by decide +kernel)

theorem scan_angleT0P28 : count angleT0P28=⟨1115303,4052165701,14723851861673,53505161756157385,21528,994399707465216,75598545994446732,0,1115303,0,0⟩ := by decide +kernel
theorem order_angleT0P28 : Band 3584 3698 angleT0P28 :=
  ordered_ok (by decide +kernel)
theorem countT0 : count angleT0 = ⟨138246943295322821149,26439449914661237829007,7564319138066034401997889,2564080841819943702501566551,4060781160501141180,30466675257011988482678652,1073775157172595576807668751219434107355074,0,76964849465341917,3927466,115414⟩ := by
  unfold angleT0
  simp only [count_append, count,scan_angleT0P0,scan_angleT0P1,scan_angleT0P2,scan_angleT0P3,scan_angleT0P4,scan_angleT0P5,scan_angleT0P6,scan_angleT0P7,scan_angleT0P8,scan_angleT0P9,scan_angleT0P10,scan_angleT0P11,scan_angleT0P12,scan_angleT0P13,scan_angleT0P14,scan_angleT0P15,scan_angleT0P16,scan_angleT0P17,scan_angleT0P18,scan_angleT0P19,scan_angleT0P20,scan_angleT0P21,scan_angleT0P22,scan_angleT0P23,scan_angleT0P24,scan_angleT0P25,scan_angleT0P26,scan_angleT0P27,scan_angleT0P28]
  decide +kernel
theorem bandT0 : Band 0 3698 angleT0 := by
  have combined := (Band.join order_angleT0P0 (Band.join order_angleT0P1 (Band.join order_angleT0P2 (Band.join order_angleT0P3 (Band.join order_angleT0P4 (Band.join order_angleT0P5 (Band.join order_angleT0P6 (Band.join order_angleT0P7 (Band.join order_angleT0P8 (Band.join order_angleT0P9 (Band.join order_angleT0P10 (Band.join order_angleT0P11 (Band.join order_angleT0P12 (Band.join order_angleT0P13 (Band.join order_angleT0P14 (Band.join order_angleT0P15 (Band.join order_angleT0P16 (Band.join order_angleT0P17 (Band.join order_angleT0P18 (Band.join order_angleT0P19 (Band.join order_angleT0P20 (Band.join order_angleT0P21 (Band.join order_angleT0P22 (Band.join order_angleT0P23 (Band.join order_angleT0P24 (Band.join order_angleT0P25 (Band.join order_angleT0P26 (Band.join order_angleT0P27 (Band.join order_angleT0P28 (show Band 3698 3698 [] from ⟨by simp,by simp⟩) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
  exact combined

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
