import Migration.Carrier.Correction.ExactChart

/-! # The two weighted bounds that ensure a positive embedded chart throughout the closed past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}
variable {A : Setup} {v : Path} {C κ N : ℝ} {p : ℕ}

theorem fast_bound {F : Pulse.Family} {f : Pulse.Profile} {w : ℝ → ℝ}
    (d : Pulse.Fast F.ε w f) (l : ℝ) (a : |l|≤F.ε/2) (n : 2≤N) (z : 0≤w N)
    (b : t≤0) (q : ℝ) :
    |f l N t q| ≤ (d 0).choose * |l| * w N := by
  have m := (d 0).choose_spec.2 l a N n q
  have i := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) b
  have h := m.2 _ i
  have r : N^2≠0 := pow_ne_zero _ (by linarith)
  simp only [iteratedDerivWithin_zero,mul_div_cancel_left₀ _ r] at h
  have y := (d 0).choose_spec.1
  exact h.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith)))

def pulseCost (F : Pulse.Family) := (F.fast_B 0).choose

theorem setup_bound (A : Setup) (b : t≤0) (q : ℝ) :
    |(A.input t q).b| ≤ pulseCost A.F * A.l := by
  have h := fast_bound (F:=A.F) A.F.fast_B _ A.window.pulse A.window.large zero_le_one b q
  rw [mul_one,abs_of_pos (show 0<amplitude A.N A.κ from rpow_pos_of_pos A.window.pos _)] at h
  exact h

theorem scale_le (b : t≤0) : scale t ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem scaled_le (b : t≤0) (x : ℝ) : |scale t*x| ≤ |x| := by
  rw [abs_mul,abs_of_pos (scale_pos t)]
  exact mul_le_of_le_one_left (abs_nonneg x) (scale_le b)

structure Safe (A : Setup) (v : Path) : Prop where
  periodic : ∀ t≤0, Function.Periodic (fun q => (v t q).Y) (2*π)
  slope : ∀ t≤0, ∀ q, |(v t q).Yq| ≤ A.e / π
  strain : ∀ t≤0, ∀ q, |(total A v).b t q| < 1/4

structure Weighted (A : Setup) (v : Path) (C : ℝ) (p : ℕ) : Prop where
  periodic : ∀ t≤0, Function.Periodic (fun q => (v t q).Y) (2*π)
  slope : ∀ t≤0, ∀ q, |(v t q).Yq| ≤ low C p A.N A.κ
  strain : ∀ t≤0, ∀ q, (|sin q|+A.d t)*|(v t q).B| ≤ low C p A.N A.κ

theorem e_pos (A : Setup) : 0<A.e := base_pos A.window.pos _

theorem Weighted.control (h : Weighted A v C p) (b : t≤0) (q : ℝ) :
    |(total A v).b t q| ≤ pulseCost A.F * A.l + C * loss p A.N * tol A.N A.κ ^ 2 := by
  have r : A.e ≤ |sin q|+A.d t :=
    (A.S.d_lower (peak_pos A.window.pos).le A.e t).trans (le_add_of_nonneg_left (abs_nonneg _))
  change |(A.input t q).b + scale t * (v t q).B| ≤ _
  refine (abs_add_le _ _).trans (add_le_add (setup_bound A b q) ((scaled_le b _).trans ?_))
  apply (mul_le_mul_iff_right₀ (e_pos A)).mp
  apply (mul_le_mul_of_nonneg_right r (abs_nonneg _)).trans
  apply (h.strain t b q).trans_eq
  unfold low radius Setup.e
  ring

end

/-! ## Strict dilation, mass positivity and a quantitative lower bound at both turns -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}
variable {A : Setup} {v : Path} {C κ N : ℝ} {p : ℕ}

theorem weighted_safe (F : Pulse.Family) (a : 0<κ) (c : 0≤C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ A : Setup, A.F=F → A.N=N → A.κ=κ →
      ∀ v : Path, Weighted A v C p → Safe A v := by
  have l : Tendsto (fun N => amplitude N κ) atTop (𝓝 0) := tendsto_rpow_neg_atTop a
  have z : Tendsto (fun N => tol N κ) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
  have w := (l.const_mul (pulseCost F)).add ((weighted_small a p C).mul z)
  rw [mul_zero,mul_zero,add_zero] at w
  filter_upwards [w.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),room a c p]
    with N u s
  rintro A rfl rfl rfl v h
  refine ⟨h.periodic,fun t b q => (h.slope t b q).trans s.slope,fun t b q => ?_⟩
  apply (h.control b q).trans_lt
  rw [pow_two,←mul_assoc (C*loss _ _)]
  exact u

namespace Safe
variable (h : Safe A v)
include h

theorem positive (b : t≤0) (q : ℝ) : 1/2 < 1 + 2*(total A v).b t q := by
  linarith [(abs_lt.mp (h.strain t b q)).1]

theorem turn (b : t≤0) (s : sin q=0) :
    A.e/2 ≤ |(total A v).z t q| := by
  have u : A.e ≤ A.d t := A.S.d_lower (peak_pos A.window.pos).le A.e t
  change |(A.input t q).z + (A.input t q).L + scale t * (v t q).Yq| ≥ _
  rw [A.turn_L s]
  have i := (scaled_le b _).trans (h.slope t b q)
  have w : |cos q| = 1 := Real.abs_cos_eq_one_iff.mpr (Real.sin_eq_zero_iff.mp s)
  have g := abs_sub_abs_le_abs_sub (A.d t * cos q) (-(scale t * (v t q).Yq))
  rw [abs_neg,sub_neg_eq_add,abs_mul,abs_of_pos (A.thickness_pos t),w,mul_one] at g
  have z := div_le_div_of_nonneg_left (e_pos A).le (by norm_num : (0:ℝ)<2) two_le_pi
  linarith

theorem mass (b : t≤0) (q : ℝ) : 0<(total A v).m t q := by
  have j : 0 < (total A v).D t q :=
    Real.sqrt_pos.mpr (by linarith [h.positive b q])
  apply mul_pos j
  by_cases s : sin q=0
  · have r := abs_pos.mp ((half_pos (e_pos A)).trans_le (h.turn b s))
    positivity
  positivity

theorem alpha (z : Solves A v) (b : t≤0) : 1/2 < 1+2*(total A v).a t := by
  rw [z.trace b]
  exact h.positive b 0

end Safe

end

/-! ## Embedding, regularity and exact laws under the two weighted bounds -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}
variable {A : Setup} {v : Path} {C κ N : ℝ} {p : ℕ}

theorem curve_eq (A : Setup) (v : Path) (t : ℝ) :
    (total A v).y t = past A.F A.S A.N A.κ A.J t + fun y => scale t * (v t y).Y := by
  funext y
  change (A.input t y).y + (A.input t y).w + scale t*(v t y).Y = _
  rw [A.value,Pi.add_apply]

theorem Safe.embedded (h : Safe A v) (z : Solves A v) (b : t≤0) :
    Embedded ((total A v).y t) A.e := by
  rw [curve_eq]
  have d (y : ℝ) := (z.slope t b y).const_mul (scale t)
  apply A.window.uniform A.S A.J b
  · intro y
    exact congrArg (fun x => scale t*x) (h.periodic t b y)
  · exact fun y => (d y).differentiableAt
  · intro y
    rw [(d y).deriv]
    exact (scaled_le b _).trans (h.slope t b y)

def Fields.Admissible (X : Fields) : Prop :=
  X.Laws ∧ ∀ t≤0, 1/2 < 1+2*X.a t ∧ (∀ q, 0<X.m t q) ∧
    (∀ q, 1/2 < 1+2*X.b t q) ∧ ∃ h, Embedded (X.y t) h

theorem Safe.admissible (h : Safe A v) (z : Solves A v) : (total A v).Admissible :=
  ⟨z.exact_chart,fun _ b => ⟨h.alpha z b,h.mass b,h.positive b,_,h.embedded z b⟩⟩

theorem admissible_of_bounds (F : Pulse.Family) (a : 0<κ) (c : 0≤C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ A : Setup, A.F=F → A.N=N → A.κ=κ →
      ∀ v : Path, Weighted A v C p → Solves A v → (total A v).Admissible := by
  filter_upwards [weighted_safe F a c p] with N h
  exact fun A e n k v w => (h A e n k v w).admissible

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.Weighted.control
#print axioms MigrationGeometry.Carrier.Correction.weighted_safe
#print axioms MigrationGeometry.Carrier.Correction.Safe.mass
#print axioms MigrationGeometry.Carrier.Correction.Safe.turn
#print axioms MigrationGeometry.Carrier.Correction.Safe.alpha
#print axioms MigrationGeometry.Carrier.Correction.Safe.embedded
#print axioms MigrationGeometry.Carrier.Correction.admissible_of_bounds
