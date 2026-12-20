import SolitonClassification.Limits.OrbitReturn

/-! # Weighted sampling and normalization independent of orientation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

def volumeW (p : Circuit) := ∫ t in (0:ℝ)..p.length, s p t

theorem volumeW_pos (g : p.slow.Chart) : 0<volumeW p :=
  intervalIntegral.integral_pos p.length_pos p.slow.w_c.sqrt.continuousOn
    (fun t _ => (s_pos g t).le) ⟨0,left_mem_Icc.mpr p.length_pos.le,s_pos g 0⟩

def factor (p : Circuit) (n : ℕ) (t : ℝ) := s p t*density p n t

theorem factor_c (g : p.slow.Chart) (n : ℕ) : Continuous (factor p n) :=
  p.slow.w_c.sqrt.mul ((p.slow.w_c.inv₀ (fun t => (g.live t).ne')).pow n)

theorem sample_c (o : Bool) (n : ℕ) (F : Test) :
    Continuous (fun t => factor p n t * read g o t F) :=
  (factor_c g n).mul (read_c g o F)

def area (o : Bool) (n : ℕ) : Reading where
  toFun F := ∫ t in (0:ℝ)..p.length, factor p n t*read g o t F
  map_add' F G := by
    simp only [map_add,mul_add]
    exact intervalIntegral.integral_add ((sample_c g o n F).intervalIntegrable _ _)
      ((sample_c g o n G).intervalIntegrable _ _)
  map_smul' c F := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (factor p n _) c]
    rw [intervalIntegral.integral_const_mul]

def Q (o : Bool) (n : ℕ) : Reading := (volumeW p)⁻¹ • area g o n

theorem Q_eq (o : Bool) (n : ℕ) (F : Test) :
    Q g o n F=(∫ t in (0:ℝ)..p.length, factor p n t*read g o t F)/volumeW p := by
  rw [div_eq_inv_mul];rfl

theorem Q_one (o : Bool) : Q g o 0 1=1 := by
  rw [Q_eq]
  simp only [factor,density,pow_zero,mul_one,map_one]
  exact div_self (volumeW_pos g).ne'

theorem Q_even (n j k : ℕ) :
    Q g true n ((frame g).atom 0 j k 1)=Q g false n ((frame g).atom 0 j k 1) := by
  simp only [Q_eq,reversed]

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.Q_eq
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.Q_one
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.Q_even
