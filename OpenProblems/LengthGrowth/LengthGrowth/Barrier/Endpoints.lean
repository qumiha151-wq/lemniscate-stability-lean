import LengthGrowth.Barrier.Coefficients

/-! The twelve endpoint pairs and scalar tests. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-! Endpoint values and mass bounds with no transcendental evaluations. -/

namespace Data
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

theorem core_size : Bounded core := by decide +kernel

theorem core_first :
    first core.k = 0 ∧
    first core.p = -1618071054806046562212732378226233114380 ∧
    first core.f = 0 ∧
    first core.g = 0 := by decide +kernel

theorem core_last :
    last core.k = 680563768529708724775858516160743437784 ∧
    last core.p = 2320563617202378552142890959298180 ∧
    last core.f = 340280847689836820856901762597963034696 ∧
    last core.g = -78288625479913641336101469560626460984 := by decide +kernel

theorem colA_size : Bounded colA := by decide +kernel

theorem colA_first :
    first colA.k = 0 ∧
    first colA.p = -20474909279760547056694065102848 ∧
    first colA.f = 0 ∧
    first colA.g = 0 := by decide +kernel

theorem colA_last :
    last colA.k = -69632617646859029803197164275607335432 ∧
    last colA.p = 575631735312177243911922065498566830072 ∧
    last colA.f = 334551606198932048592553152134304074304 ∧
    last colA.g = 236434499731997255844066826614927525120 := by decide +kernel

theorem colB_size : Bounded colB := by decide +kernel

theorem colB_first :
    first colB.k = 0 ∧
    first colB.p = -1047240946963644227762151183351808 ∧
    first colB.f = 0 ∧
    first colB.g = 0 := by decide +kernel

theorem colB_last :
    last colB.k = -406033758443553117220803317484832747992 ∧
    last colB.p = -69632165276727335540662162820436291960 ∧
    last colB.f = -33417768287890373504869190048409276624 ∧
    last colB.g = 287842912999057587456015863135783985776 := by decide +kernel

theorem radius_size : Light radius := by decide +kernel

theorem radius_ends : 0 < first radius ∧ last radius * 10^9 < grid := by decide +kernel

end Data

end

end LengthGrowth.Barrier
