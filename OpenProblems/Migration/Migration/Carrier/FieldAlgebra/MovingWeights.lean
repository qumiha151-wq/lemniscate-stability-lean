import Migration.Carrier.FieldAlgebra.RealCalculus

/-! # Sharp real Fourier multipliers for the geometric weights in Section 4 -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace FieldAlgebra

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra

/-- A coefficient can act on both split components without itself decaying in time. -/
structure Acts (k : ℕ) (N A : ℝ) (F : Field) : Prop where
  pos : 0≤A
  apply : ∀ {ℓ : ℕ} {B : ℝ} {G : Field}, ℓ≤2 → Size k N ℓ B G → Size k N ℓ (A*B) (F*G)

namespace Acts

theorem onField (h : Acts k N A F) (g : Size k N ℓ B G) (j : ℓ≤2 := by decide) :
    Size k N ℓ (A*B) (F*G) := h.apply j g

theorem mono (h : Acts k N A F) (b : A≤B) : Acts k N B F :=
  ⟨h.pos.trans b,fun j g => (h.apply j g).mono (mul_le_mul_of_nonneg_right b g.pos)⟩

theorem congr (h : Acts k N A F) (e : ∀ t q, F t q=G t q) : Acts k N A G :=
  (funext fun t => funext (e t) : F=G) ▸ h

theorem mul (h : Acts k N A F) (g : Acts k N B G) : Acts k N (A*B) (F*G) := by
  refine ⟨mul_nonneg h.pos g.pos,fun j r => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact h.apply j (g.apply j r)

theorem add (h : Acts k N A F) (g : Acts k N B G) : Acts k N (A+B) (F+G) := by
  refine ⟨add_nonneg h.pos g.pos,fun j r => ?_⟩
  rw [add_mul,add_mul]
  exact (h.apply j r).add (g.apply j r)

theorem sub (h : Acts k N A F) (g : Acts k N B G) : Acts k N (A+B) (F-G) := by
  refine ⟨add_nonneg h.pos g.pos,fun j r => ?_⟩
  rw [add_mul,sub_mul]
  exact (h.apply j r).sub (g.apply j r)

theorem smul (h : Acts k N A F) (x : ℝ) : Acts k N (|x| * A) (x • F) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.pos,fun j r => ?_⟩
  rw [mul_assoc,smul_mul_assoc]
  exact (h.apply j r).smul x

theorem space (k : ℕ) (N : ℝ) (c : Continuous d) (b : ∀ q, |d q| ≤ B) :
    Acts k N B (fun _ q => d q) :=
  ⟨(abs_nonneg _).trans (b 0),fun _ r => r.space c b⟩

theorem one (k : ℕ) (N : ℝ) : Acts k N 1 1 :=
  ⟨zero_le_one,fun _ r => by simpa using r⟩

end Acts

theorem Size.acts [v : Valid k N] (h : Size k N 0 A F) : Acts k N (factor k N*A) F :=
  ⟨mul_nonneg (factor_pos k v.n).le h.pos,fun j r => h.mul r j⟩

end

/-! ## Moving multipliers act on real Fourier densities -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra
open SlowHeat.Parameters
variable {S l e : ℝ} {c : ℕ → ℝ} {W : ℝ → ℝ → ℂ}

variable [v : Valid k N]

theorem sweep (m : Multiplier N A S W) (r : k+48≤J) (h : Control J N B c d l)
    (f : ∀ t q, W q (d t) = ↑(F t q)) : Acts k N (TimeSynthesis.cost J k N B c A S) F := by
  constructor
  · have n : 1≤N := le_trans (by norm_num : (1:ℝ)≤2) v.n
    have i := expense_pos (rate_one (cap_one J c) J) k
    have z := spread_nonneg n h m.scale m.size
    exact add_nonneg m.size (mul_nonneg (factor_pos k v.n).le (mul_nonneg i.le z))
  intro ℓ K G j g
  have p := g.pos
  obtain ⟨U,t,b⟩ := g
  obtain ⟨w,e⟩ := m.action p t.joint b v.n r h v.a j
  rw [mul_comm K,cost_linear] at w
  refine ⟨_,⟨w.joint,w.integrable,fun x q => ?_⟩,w.bound⟩
  rw [e,f,t.time,Pi.mul_apply,Pi.mul_apply,Complex.ofReal_mul]

/-- A shift by a constant in log thickness preserves every derivative and the
integrated deviation from the end value. -/
theorem rescale (n : 0<N) (h : Control J N B c d l) (p : 0<K)
    (b : ∀ t, K*d t ∈ Icc (lower N) (upper N)) :
    Control J N B c (fun t => K*d t) (K*l) := by
  obtain ⟨_,a,w⟩ := log_range h n
  have e : (fun t => log (K*d t) - log (K*l)) = (fun t => log (d t)-log l) := by
    funext t
    rw [log_mul p.ne' (w t).ne',log_mul p.ne' a.ne']
    ring
  refine ⟨contDiff_const.mul h.smooth,b,
    ⟨tendsto_const_nhds.mul h.ends.1,tendsto_const_nhds.mul h.ends.2⟩,
    ?_,?_,fun j i => ?_⟩
  · rw [e]; exact h.integrable
  · simpa only [log_mul p.ne' (w _).ne',log_mul p.ne' a.ne',add_sub_add_left_eq_sub] using h.distance
  have z : SlowHeat.logOf (fun t => K*d t) = (fun t => log K + SlowHeat.logOf d t) := by
    funext t; exact log_mul p.ne' (w _).ne'
  have u : iteratedDeriv (j+1) (SlowHeat.logOf (fun t => K*d t)) =
      iteratedDeriv (j+1) (SlowHeat.logOf d) := by
    rw [z]; funext t; exact iteratedDeriv_const_add (Nat.succ_pos j) _
  rw [u]
  exact h.derivatives j i

end

/-! ## Sharp dependence on the physical lower thickness -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra
open SlowHeat.Parameters
variable {S l e : ℝ} {c : ℕ → ℝ} {W : ℝ → ℝ → ℂ}
open MovingDensity (R)
variable [v : Valid k N]

def rad (d : ℝ → ℝ) : Field := fun t q => R (d t) q

def tick (d : ℝ → ℝ) : Field := fun t _ => d t

def sine : Field := fun _ q => sin q
def cosine : Field := fun _ q => cos q

theorem sine_acts (k : ℕ) (N : ℝ) : Acts k N 1 sine :=
  Acts.space k N continuous_sin abs_sin_le_one

theorem cosine_acts (k : ℕ) (N : ℝ) : Acts k N 1 cosine :=
  Acts.space k N continuous_cos abs_cos_le_one

theorem sharp_ratio (r : k+48≤J) (h : Control J N B c d l)
    (a : lower N ≤ e) (b : ∀ t, e≤d t) :
    Acts k N (TimeSynthesis.cost J k N B c 1 16) (fun t _ => e / d t) := by
  have n := zero_lt_two.trans_le v.n
  have m : 0<lower N := rpow_pos_of_pos n _
  have p := m.trans_le a
  have z : ∀ t, lower N/e*d t ∈ Icc (lower N) (upper N) := by
    intro t
    constructor
    · rw [div_mul_eq_mul_div,le_div_iff₀ p]
      exact mul_le_mul_of_nonneg_left (b t) m.le
    exact (mul_le_of_le_one_left (p.le.trans (b t)) ((div_le_one p).mpr a)).trans (h.range t).2
  have u := rescale n h (div_pos m p) z
  have w : Multiplier N 1 16 (fun _ => ratio (lower N) 0) :=
    ⟨fun _ _ => continuous_const,fun _ => (lower_ratio n).bound 0,zero_le_one,by norm_num⟩
  apply sweep w r u
  intro t q
  simp only [ratio,R,sin_zero,abs_zero,zero_add,← Complex.ofReal_div]
  congr 1
  have y := p.trans_le (b t)
  field_simp

theorem thickness_action (r : k+48≤J) (h : Control J N B c d l) :
    Acts k N (TimeSynthesis.cost J k N B c 1 1 * upper N) (tick d) := by
  rw [← cost_linear,one_mul]
  exact sweep (thickness_bound (zero_lt_two.trans_le v.n)) r h (fun _ _ => rfl)

theorem thickness_share (r : k+48≤J) (h : Control J N B c d l) :
    Acts k N (TimeSynthesis.cost J k N B c 1 17) (tick d / rad d) := by
  apply sweep (share_bound (zero_lt_two.trans_le v.n)) r h
  intro t q
  change ↑(d t)/(R (d t) q:ℂ) = ↑(d t / R (d t) q)
  rw [Complex.ofReal_div]

theorem sharp_rad (r : k+48≤J) (h : Control J N B c d l)
    (a : lower N ≤ e) (b : ∀ t, e≤d t) :
    Acts k N (TimeSynthesis.cost J k N B c 1 16 * TimeSynthesis.cost J k N B c 1 17)
      (fun t q => e / R (d t) q) := by
  refine ((sharp_ratio r h a b).mul (thickness_share r h)).congr fun t q => ?_
  change e / d t * (d t / R (d t) q) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ ((log_range h (zero_lt_two.trans_le v.n)).2.2 t).ne']

end

/-! ## The mass weight as a positive affine function of squared thickness -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra
open SlowHeat.Parameters
variable {S l e : ℝ} {c : ℕ → ℝ} {W : ℝ → ℝ → ℂ}

open MovingDensity (R)

def metric (δ q : ℝ) := sin q ^ 2 + δ ^ 2 * cos q ^ 2

def densityWeight (d : ℝ → ℝ) : Field := fun t q => metric (d t) q

theorem real_mass (δ q : ℝ) : ↑(metric δ q) = wm δ q := by
  simp only [metric,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  exact (LowMass.wm_split δ q).symm

theorem metric_pos (a : 0<δ) (q : ℝ) : 0<metric δ q := by
  have z := Real.sin_sq_add_cos_sq q
  by_cases e : sin q=0
  · have r : cos q^2=1 := by simpa [e] using z
    rw [metric,r]; positivity
  unfold metric; positivity

theorem metric_cmp (a : 0<δ) (b : δ≤1) (q : ℝ) :
    metric δ q ≤ R δ q ^2 ∧ R δ q ^2 ≤ 4*metric δ q := by
  have m : metric δ q = sin q^2+δ^2-δ^2*sin q^2 := by
    unfold metric
    linear_combination δ^2 * Real.sin_sq_add_cos_sq q
  have n : δ^2≤1 := by nlinarith
  rw [m,R]
  constructor
  · nlinarith [sq_abs (sin q),abs_nonneg (sin q),mul_nonneg (sq_nonneg δ) (sq_nonneg (sin q))]
  have z : δ^2*sin q^2≤sin q^2 := mul_le_of_le_one_left (sq_nonneg _) n
  have u : δ^2*sin q^2≤δ^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq q])
  nlinarith [sq_abs (sin q),sq_nonneg (|sin q|-δ)]

theorem double_control {f : ℝ → ℂ} (h : MovingDensity.Control f A S) (g : ContDiff ℝ ∞ f) :
    MovingDensity.Control (fun t => f (2*t)) A (2*S) := by
  refine ⟨h.pos,mul_nonneg (by norm_num) h.rate,(g.comp (contDiff_const.mul contDiff_id)).contDiffAt,
    fun n => ?_⟩
  have z : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_comp_const_smul (g.of_le z) 2]
  dsimp only
  rw [mul_zero,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h.bound n) (by positivity : (0:ℝ)≤2^n)).trans_eq
    (by unfold MovingDensity.major; rw [mul_pow]; ring)

theorem inverse_mass (a : 0<δ) (q : ℝ) :
    MovingDensity.Control (fun t => (↑(metric (δ*exp t) q):ℂ)⁻¹) (metric δ q)⁻¹ 32 := by
  let x := sin q^2
  let y := δ^2*cos q^2
  have u : 0≤x := sq_nonneg _
  have r : 0≤y := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : (fun t => (↑(metric (δ*exp t) q):ℂ)⁻¹) =
      fun t => (MovingDensity.factor x y (2*t))⁻¹ := by
    funext t
    rw [metric,MovingDensity.factor,two_mul,exp_add]
    dsimp [x,y]
    ring_nf
  rw [e]
  change MovingDensity.Control _ (x+y)⁻¹ 32
  rcases r.eq_or_lt with z|z
  · have p : 0<x := by simpa only [← z,add_zero] using (show 0<x+y from metric_pos a q)
    simpa [MovingDensity.factor,← z,abs_of_pos p] using
      MovingDensity.Control.const (x:ℂ)⁻¹ (by norm_num : (0:ℝ)≤32)
  have m := double_control (MovingDensity.reciprocal_control u z)
    ((MovingDensity.factor_smooth x y).inv (MovingDensity.factor_pos u z))
  norm_num at m
  exact m

end

/-! ## Uniform estimates for sine over radius and radius squared over mass -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra
open SlowHeat.Parameters
variable {S l e : ℝ} {c : ℕ → ℝ} {W : ℝ → ℝ → ℂ}
open MovingDensity (R)
variable [v : Valid k N]

theorem signed_share (r : k+48≤J) (h : Control J N B c d l) :
    Acts k N (TimeSynthesis.cost J k N B c 1 16) (sine / rad d) := by
  have n := zero_lt_two.trans_le v.n
  let W := fun q δ => (sin q:ℂ)/(R δ q:ℂ)
  have m : Multiplier N 1 16 W := by
    refine ⟨fun δ u => (Complex.continuous_ofReal.comp continuous_sin).div
      (Complex.continuous_ofReal.comp (radius_cont δ)) (fun q =>
        Complex.ofReal_ne_zero.mpr (radius_positive (inside_pos n u) q).ne'),
      ?_,zero_le_one,by norm_num⟩
    intro q δ u
    have p := inside_pos n u
    unfold localize
    simp only [W,ray_radius,div_eq_mul_inv]
    apply ((MovingDensity.rayR_inv p q).scale _).mono _ le_rfl
    rw [Complex.norm_real,Real.norm_eq_abs,← div_eq_mul_inv,div_le_one (radius_positive p q)]
    exact le_add_of_nonneg_right p.le
  apply sweep m r h
  intro t q
  exact (Complex.ofReal_div _ _).symm

def metricRatio (q δ : ℝ) := (R δ q:ℂ)^2/(metric δ q:ℂ)

theorem metric_multiplier (n : 1≤N) : Multiplier N 4 34 metricRatio := by
  refine ⟨fun δ i => ?_,?_,by norm_num,by norm_num⟩
  · have p := inside_pos (zero_lt_one.trans_le n) i
    have m : Continuous (metric δ) := by unfold metric; fun_prop
    exact ((Complex.continuous_ofReal.comp (radius_cont δ)).pow 2).div
      (Complex.continuous_ofReal.comp m) (fun q => Complex.ofReal_ne_zero.mpr (metric_pos p q).ne')
  intro q δ u
  have p := inside_pos (zero_lt_one.trans_le n) u
  have m : δ≤1 := u.2.trans (rpow_le_one_of_one_le_of_nonpos n (by norm_num))
  have i : MovingDensity.Control (MovingDensity.rayR δ q) (R δ q) 1 :=
    MovingDensity.factor_control (abs_nonneg _) p.le
  unfold localize
  simp only [metricRatio,ray_radius,sq,div_eq_mul_inv]
  apply ((i.mul i).mul (inverse_mass p q)).mono _ (by norm_num)
  rw [←sq,← div_eq_mul_inv,div_le_iff₀ (metric_pos p q)]
  exact (metric_cmp p m q).2

theorem ratio_action (r : k+48≤J) (h : Control J N B c d l) :
    Acts k N (TimeSynthesis.cost J k N B c 4 34) ((rad d)^2 / densityWeight d) := by
  apply sweep (metric_multiplier (le_trans (by norm_num : (1:ℝ)≤2) v.n)) r h
  intro t q
  simp only [metricRatio,Pi.div_apply,Pi.pow_apply,rad,densityWeight,
    Complex.ofReal_div,Complex.ofReal_pow]

end

/-! ## One logarithmic allowance for every geometric coefficient -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra
open SlowHeat.Parameters
variable {S l e : ℝ} {c : ℕ → ℝ} {W : ℝ → ℝ → ℂ}

open MovingDensity (R)

structure Weights (k : ℕ) (N e : ℝ) (d : ℝ → ℝ) (A : ℝ) : Prop where
  n : 2≤N
  a : 2≤k
  base_positive : 0<e
  floor : ∀ t, e≤d t
  ceiling : ∀ t, d t≤upper N
  one : 1≤A
  product : factor k N≤A
  thickness : Acts k N (A*upper N) (tick d)
  reciprocal : Acts k N (A*e⁻¹) (tick d)⁻¹
  inverse_radius : Acts k N (A*e⁻¹) (rad d)⁻¹
  share : Acts k N A (tick d / rad d)
  sine_share : Acts k N A (sine / rad d)
  mass_ratio : Acts k N A ((rad d)^2 / densityWeight d)

def allowance (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  let p := TimeSynthesis.cost J k N B c
  1+factor k N+p 1 1+p 1 16+p 1 17+p 1 16*p 1 17+p 4 34

theorem allowance_log (J k : ℕ) (c : ℕ → ℝ) (p : 0≤B) : LogBound (allowance J k B c) := by
  have t (A S : ℝ) (a : 0≤A) (s : 0≤S) :=
    LogBound.cost_bound (LogBound.const a) (LogBound.const s) p J k c
  have i := t 1 16 zero_le_one (by norm_num)
  have j := t 1 17 zero_le_one (by norm_num)
  exact ((((((LogBound.const zero_le_one).add (LogBound.factor_bound k)).add
    (t 1 1 zero_le_one zero_le_one)).add i).add j).add (i.mul j)).add (t 4 34 (by norm_num) (by norm_num))

theorem scaled_inverse (h : Acts k N A (fun t q => e/F t q)) (p : 0<e) :
    Acts k N (A*e⁻¹) F⁻¹ := by
  have m := h.smul e⁻¹
  rw [abs_of_pos (inv_pos.mpr p),mul_comm] at m
  refine m.congr fun t q => ?_
  change e⁻¹ * (e / F t q) = (F t q)⁻¹
  rw [div_eq_mul_inv,inv_mul_cancel_left₀ p.ne']

theorem geometric_weights [v : Valid k N] (r : k+48≤J) (h : Control J N B c d l)
    (a : lower N ≤ e) (b : ∀ t, e≤d t) : Weights k N e d (allowance J k B c N) := by
  have n := zero_lt_two.trans_le v.n
  have w : 0<upper N := rpow_pos_of_pos n _
  have p : 0<e := (show 0<lower N from rpow_pos_of_pos n _).trans_le a
  have i := thickness_action r h
  have f := sharp_ratio r h a b
  have g := sharp_rad r h a b
  have s := thickness_share r h
  have y := signed_share r h
  have z := ratio_action r h
  have u := nonneg_of_mul_nonneg_left i.pos w
  have u₁ := f.pos
  have u₂ := g.pos
  have u₃ := s.pos
  have u₄ := z.pos
  have u₅ := (factor_pos k v.n).le
  refine ⟨v.n,v.a,p,b,fun t => (h.range t).2,?_,?_,i.mono
    (mul_le_mul_of_nonneg_right ?_ w.le),?_,?_,s.mono ?_,y.mono ?_,z.mono ?_⟩
  · unfold allowance; linarith
  · unfold allowance; linarith
  · unfold allowance; linarith
  · apply scaled_inverse _ p
    exact f.mono (by unfold allowance; linarith)
  · apply scaled_inverse _ p
    exact g.mono (by unfold allowance; linarith)
  all_goals unfold allowance; linarith

end

/-! ## Application to every admissible heat extension -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis SpectralData
variable {N A B C K L M t q ξ η δ κ : ℝ} {k J j ℓ : ℕ} {σ a w : ℂ}
variable {d X Y : ℝ → ℝ}
variable {U V Z : ℝ → ℝ → ℂ} {F G H : ℝ → ℝ → ℝ}
variable {u v : Source} {x y z : Solution}
variable {i : Port} {s r : ℝ → MovingDensity.State}
open TimeAlgebra
open SlowHeat.Parameters
variable {S l e : ℝ} {c : ℕ → ℝ} {W : ℝ → ℝ → ℂ}

namespace Weights

variable (h : Weights k N e d A)

theorem valid (h : Weights k N e d A) : Valid k N := ⟨h.n,h.a⟩

include h

theorem positive : 0<A := zero_lt_one.trans_le h.one
theorem actual (t : ℝ) : 0<d t := h.base_positive.trans_le (h.floor t)
theorem radius (t q : ℝ) : 0<rad d t q := radius_positive (h.actual t) q

theorem small : upper N ≤ 1 := rpow_le_one_of_one_le_of_nonpos
  (le_trans (by norm_num : (1:ℝ)≤2) h.n) (by norm_num)

theorem thin (t : ℝ) : d t≤1 := (h.ceiling t).trans h.small
theorem base_le : e≤1 := (h.floor 0).trans (h.thin 0)

theorem time : Acts k N A (tick d) :=
  h.thickness.mono (mul_le_of_le_one_right h.positive.le h.small)

theorem radial : Acts k N (1+A) (rad d) :=
  (Acts.space k N continuous_sin.abs (fun q => by rw [abs_abs]; exact abs_sin_le_one q)).add h.time

theorem normalized : Acts k N (A^2+A^2) (densityWeight d / (rad d)^2) := by
  have z := h.share.mul (cosine_acts k N)
  rw [mul_one] at z
  rw [sq]
  refine ((h.sine_share.mul h.sine_share).add (z.mul z)).congr fun t q => ?_
  simp only [sine,cosine,densityWeight,metric,Pi.mul_apply,Pi.add_apply,Pi.div_apply,
    Pi.pow_apply,tick,div_eq_mul_inv,Pi.inv_apply]
  ring

end Weights

theorem actual_weights (a : 2≤k) (r : k+48≤J) :
    ∃ X : ℝ → ℝ, LogBound X ∧ ∀ᶠ N in atTop, ∀ κ, admissible κ →
      ∀ b : SlowHeat.Band, b.m=count N →
        Weights k N (base N κ) (SlowHeat.Parameters.thickness b J N κ) (X N) := by
  obtain ⟨B,p,c,u⟩ := controls J
  refine ⟨allowance J k B c,allowance_log _ _ _ p.le,?_⟩
  filter_upwards [u,eventually_ge_atTop 2] with N m n
  let _ : Valid k N := ⟨n,a⟩
  intro κ v b i
  have z := peak_pos (zero_lt_two.trans_le n)
  exact geometric_weights r (m.2.2 κ v b i).1 (base_size m.1 v).1
    (fun t => (b.thick_range z.le J _ t).1)

end

end FieldAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.FieldAlgebra.Acts.onField
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Acts.mul
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Acts.space
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Size.acts
#print axioms MigrationGeometry.Carrier.FieldAlgebra.sweep
#print axioms MigrationGeometry.Carrier.FieldAlgebra.rescale
#print axioms MigrationGeometry.Carrier.FieldAlgebra.sharp_ratio
#print axioms MigrationGeometry.Carrier.FieldAlgebra.thickness_action
#print axioms MigrationGeometry.Carrier.FieldAlgebra.thickness_share
#print axioms MigrationGeometry.Carrier.FieldAlgebra.sharp_rad
#print axioms MigrationGeometry.Carrier.FieldAlgebra.real_mass
#print axioms MigrationGeometry.Carrier.FieldAlgebra.metric_pos
#print axioms MigrationGeometry.Carrier.FieldAlgebra.metric_cmp
#print axioms MigrationGeometry.Carrier.FieldAlgebra.double_control
#print axioms MigrationGeometry.Carrier.FieldAlgebra.inverse_mass
#print axioms MigrationGeometry.Carrier.FieldAlgebra.signed_share
#print axioms MigrationGeometry.Carrier.FieldAlgebra.metric_multiplier
#print axioms MigrationGeometry.Carrier.FieldAlgebra.ratio_action
#print axioms MigrationGeometry.Carrier.FieldAlgebra.allowance_log
#print axioms MigrationGeometry.Carrier.FieldAlgebra.scaled_inverse
#print axioms MigrationGeometry.Carrier.FieldAlgebra.geometric_weights
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Weights.normalized
#print axioms MigrationGeometry.Carrier.FieldAlgebra.Weights.radius
#print axioms MigrationGeometry.Carrier.FieldAlgebra.actual_weights
