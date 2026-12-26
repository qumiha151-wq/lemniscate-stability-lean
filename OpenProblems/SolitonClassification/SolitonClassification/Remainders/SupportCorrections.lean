import SolitonClassification.Remainders.SupportClock

/-! # The position and momentum corrections for a free interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}

namespace Face
def dr (d : Face) (x : ℝ) :=
  d.z.v (d.time x)*d.z.F (d.time x)/(2*omega0)
def slope (d : Face) (x : ℝ) := d.z.clock (d.time x)*(d.r x/omega0)
def err (d : Face) (x : ℝ) := d.r x*(d.slope x-d.r x^2/pulse d)
end Face
namespace Lifted
variable (l : Lifted d L X φ)
include l

theorem force_d (i : x∈Icc L X) :
    HasDerivAt d.force (moveL (d.E x) (wave (φ x)) (d.r x) d.z.D) x := by
  apply ((Face.U_d (l.active _ i)).const_mul d.z.D).congr_deriv
  rw [l.frame _ i,moveL]
  ring

theorem direction_d (i : x∈Icc L X) :
    HasDerivAt d.E
      (moveE (d.E x) (d.force x) (wave (φ x)) (d.dr x)/d.r x) x := by
  have h := Face.r_pos (l.active x i)
  have c := Complex.ofReal_ne_zero.mpr h.ne'
  have u : HasDerivAt d.r (d.dr x) x := Face.r_d (l.active x i)
  have v : HasDerivAt d.V (moveV (d.E x) (d.force x) (wave (φ x))) x := l.V_d i
  refine HasDerivAt.congr_of_eventuallyEq (f:=d.V/(fun t => (d.r t:ℂ)))
    ((v.div u.ofReal_comp c).congr_deriv ?_) ?_
  · rw [moveE,d.V_factor]
    field_simp
  filter_upwards [d.r_c.continuousAt.eventually (lt_mem_nhds h)] with t j
  rw [Pi.div_apply,d.V_factor,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr j.ne')]
end Lifted
namespace Face

def CU (d : Face) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(pulse d/d.r x):ℂ)*first (d.E x) (P (φ x))
def CV (d : Face) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(pulse d/d.r x^2):ℂ)*rhs (d.E x) (d.force x) (Q (φ x))
def RU (d : Face) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(pulse d/d.r x^2):ℂ)*remU (d.E x) (d.force x) (wave (φ x)) (d.dr x) (d.err x) (P (φ x))
def RV (d : Face) (φ : ℝ → ℝ) (x : ℝ) :=
  (↑(pulse d/d.r x^3):ℂ)*remV (d.E x) (d.force x) (wave (φ x)) (d.dr x) (d.err x) (Q (φ x))
    (d.r x) d.z.D

end Face

namespace Lifted
variable (l : Lifted d L X φ)
include l

theorem adjusted_U (i : x∈Icc L X) :
    HasDerivAt (fun t => d.U t-d.CU φ t) (d.V x-d.RU φ x) x := by
  have b := Face.r_pos (l.active x i)
  have a : HasDerivAt d.r (d.dr x) x := Face.r_d (l.active x i)
  have c := ((hasDerivAt_const x (pulse d)).div a b.ne').ofReal_comp
  have w := ((l.direction_d i).div_const (γ:ℂ)).mul ((P_d _).scomp x (l.clock _ i))
  apply ((l.U_d i).sub (c.mul w)).congr_deriv
  rw [Complex.real_smul]
  simp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply,d.V_factor,Face.RU,remU,first,
    Face.err,Face.slope]
  push_cast
  have r := Complex.ofReal_ne_zero.mpr b.ne'
  have t := Complex.ofReal_ne_zero.mpr (pulse_pos d).ne'
  have g := Complex.ofReal_ne_zero.mpr γ_pos.ne'
  field_simp
  ring

theorem adjusted_V (i : x∈Icc L X) :
    HasDerivAt (fun t => d.V t-d.CV φ t) (-d.force x-d.RV φ x) x := by
  have b := Face.r_pos (l.active x i)
  have a : HasDerivAt d.r (d.dr x) x := Face.r_d (l.active x i)
  have c := ((hasDerivAt_const x (pulse d)).div (a.pow 2) (sq_pos_of_pos b).ne').ofReal_comp
  have w := dRhs_at (l.direction_d i) (l.force_d i) ((Q_d _).scomp x (l.clock _ i))
  apply ((l.V_d i).sub (c.mul w)).congr_deriv
  rw [Complex.real_smul]
  simp only [Function.comp_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    Face.RV,remV,Face.err,Face.slope,freq2,overtone,dRhs,rhs]
  push_cast
  simp only [map_mul,map_div₀,Complex.conj_ofReal]
  have r := Complex.ofReal_ne_zero.mpr b.ne'
  have t := Complex.ofReal_ne_zero.mpr (pulse_pos d).ne'
  field_simp
  ring

end Lifted

end

/-! ## Uniform constants for the support corrections -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}

def forceCap := Circuit.universal/D

theorem forceCap_pos : 0<forceCap :=
  div_pos (lt_of_lt_of_le zero_lt_one Circuit.universal_large) D_pos

structure Confined (d : Face) : Prop where
  force : ∀ t, ‖d.force t‖≤forceCap
  gen : ‖d.z.D‖≤Profile.scaleBound

theorem dr_cap (h : Confined d) (k : d.κ≤d.r t) :
    |d.dr t|≤2*forceCap := by
  have a := Face.live k
  have f := d.z.F_bound (d.time t)
  rw [←norm_mul,d.load,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos] at f
  rw [Face.dr,abs_div,abs_mul,abs_of_pos (mul_pos (by norm_num) omega0_pos),
    div_le_iff₀ (mul_pos (by norm_num) omega0_pos)]
  apply (mul_le_mul (d.z.v_bound a) (f.trans
    (mul_le_mul_of_nonneg_left (h.force _) D_pos.le)) (abs_nonneg _) zero_le_one).trans
  rw [D]
  linarith only [mul_pos forceCap_pos omega0_pos]

theorem Lifted.err_bound (l : Lifted d L X φ) (h : Confined d) (i : t∈Icc L X) :
    |d.err t|≤2*forceCap := by
  have a := Face.r_pos (l.active t i)
  rw [Face.err,abs_mul,abs_of_pos a]
  apply (mul_le_mul_of_nonneg_left (l.phase_error i) a.le).trans
  field_simp
  linarith only [h.force t,forceCap_pos]

def phaseInputs (d : Face) (φ : ℝ → ℝ) (x : ℝ) : Values :=
  ![d.E x,d.force x,wave (φ x),d.dr x,d.err x,P (φ x),Q (φ x),d.r x,d.z.D]

theorem inputs_bounded :
    ∃ C : ℝ, ∀ d : Face, Confined d → ∀ L X φ, Lifted d L X φ →
      ∀ t∈Icc L X, ‖phaseInputs d φ t‖≤C := by
  obtain ⟨u,p⟩ := bound_P
  obtain ⟨v,q⟩ := bound_Q
  let B := 2*forceCap+Profile.scaleBound+|u|+|v|
  have a : 1≤B := by
    unfold B
    linarith only [forceCap_pos,Profile.scale_large,abs_nonneg u,abs_nonneg v]
  have f : 2*forceCap≤B := by
    unfold B
    linarith only [Profile.scale_large,abs_nonneg u,abs_nonneg v]
  refine ⟨B,?_⟩
  intro d h L X φ l t i
  rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans a)]
  intro j
  fin_cases j
  · exact (Face.E_norm (l.active t i)).trans_le a
  · exact (h.force t).trans (by linarith only [f,forceCap_pos])
  · exact (wave_unit _).trans_le a
  · change ‖(d.dr t:ℂ)‖≤B
    rw [Complex.norm_real,Real.norm_eq_abs];exact (dr_cap h (l.active t i)).trans f
  · change ‖(d.err t:ℂ)‖≤B
    rw [Complex.norm_real,Real.norm_eq_abs];exact (l.err_bound h i).trans f
  · exact (p _).trans (by unfold B;linarith only [Profile.scale_large,forceCap_pos,le_abs_self u,abs_nonneg v])
  · exact (q _).trans (by unfold B;linarith only [Profile.scale_large,forceCap_pos,abs_nonneg u,le_abs_self v])
  · change ‖(d.r t:ℂ)‖≤B
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (d.r_nn t)]
    exact (d.r_le t).trans a
  · exact h.gen.trans (by unfold B;linarith only [forceCap_pos,abs_nonneg u,abs_nonneg v])

structure Enclosure (M : ℝ) : Prop where
  large : 1≤M
  bound : ∀ {d}, Confined d → ∀ {L X φ}, Lifted d L X φ →
    ∀ x∈Icc L X, ∀ j, ‖vector (phaseInputs d φ x) j‖≤M

theorem enclosure : ∃ M, Enclosure M := by
  obtain ⟨C,g⟩ := inputs_bounded
  obtain ⟨M,h⟩ := (isCompact_closedBall (0:Values) C).exists_bound_of_continuousOn
    vector_c.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro d y L X φ l t i j
  exact (norm_le_pi_norm (vector (phaseInputs d φ t)) j).trans
    ((h _ (by simpa using g d y L X φ l t i)).trans (le_max_right _ _))

structure LocalCosts (d : Face) (φ : ℝ → ℝ) (M t : ℝ) : Prop where
  cu : ‖d.CU φ t‖≤M*pulse d/d.r t
  cv : ‖d.CV φ t‖≤M*pulse d/d.r t^2
  ru : ‖d.RU φ t‖≤M*pulse d/d.r t^2
  rv : ‖d.RV φ t‖≤M*pulse d/d.r t^3

theorem Enclosure.costs (c : Enclosure M) (h : Confined d) (l : Lifted d L X φ)
    (i : x∈Icc L X) : LocalCosts d φ M x := by
  have b := c.bound h l x i
  have w (j : Fin 4) (s : ℝ) (a : 0<s) :
      ‖(↑(pulse d/s):ℂ)*vector (phaseInputs d φ x) j‖≤M*pulse d/s := by
    have e := div_pos (pulse_pos d) a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e,mul_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (b j) e.le
  have a := Face.r_pos (l.active _ i)
  exact ⟨w 0 _ a,w 1 _ (sq_pos_of_pos a),w 2 _ (sq_pos_of_pos a),w 3 _ (pow_pos a 3)⟩

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Lifted.adjusted_U
#print axioms ClosedSimilarity.Limits.Remainders.Lifted.adjusted_V
#print axioms ClosedSimilarity.Limits.Remainders.enclosure
#print axioms ClosedSimilarity.Limits.Remainders.Enclosure.costs
