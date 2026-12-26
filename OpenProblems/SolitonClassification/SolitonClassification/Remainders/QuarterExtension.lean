import SolitonClassification.Remainders.PeakSymmetrization

/-! # Extend the peak clock when its transverse component exceeds the cutoff scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
theorem gap_angle (f : Stage p C) : π/2-stopAngle p C≤60*C*μ p := by
  have h := half_sin (sub_nonneg.mpr f.angle_lt.le)
    (show π/2-stopAngle p C≤π/2 by linarith only [f.angle_pos])
  rw [sin_pi_div_two_sub,f.stop_cos] at h
  linarith only [h]

theorem small_width (f : Stage p C) (h : x≤π/2) : x-stopAngle p C≤60*C*μ p := by
  linarith only [h,gap_angle f]

theorem radius_floor (f : Stage p C) (i : e^2=1) (j : x∈Icc 0 (stopAngle p C)) :
    15*C*μ p≤(f.side i).r x := by
  linarith only [f.room j,(f.central i).lower _ j]

theorem rise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (u : a≤b)
    (h : ∀ x ∈ Icc a b, ∃ y, HasDerivAt g y x ∧ ‖y‖≤K) :
    ‖g b-g a‖≤K*(b-a) := by
  refine norm_barrier (f:=fun t => g t-g a) (B:=fun t => K*(t-a)) (by simp) ?_
    (right_mem_Icc.mpr u)
  intro t j
  obtain ⟨y,d,w⟩ := h _ j
  exact ⟨y,K,d.sub_const _,by simpa using (((hasDerivAt_id' t).sub_const a).const_mul K),w⟩

structure Budget (p : Profile) (C : ℝ) : Prop extends Stage p C where
  force : forceBound≤C
  correct : ∃ M, Correctors M ∧ M*(√2*omega0)≤C

namespace Budget
variable (g : Budget p C)
include g

theorem factors (i : e^2=1) (a : Lift (g.side i) X φ) (j : x∈Icc 0 X) :
    let d := g.side i
    ‖d.CU φ x‖≤C*μ p^2 ∧ ‖d.CV φ x‖≤C*μ p ∧ ‖d.RU φ x‖≤C*μ p ∧ ‖d.RV φ x‖≤C := by
  obtain ⟨M,w,k⟩ := g.correct
  have t := w.costs (g.central i).limited a j
  have l : M*beat (g.side i)≤C*μ p^3 := by
    rw [Stage.side,beat_eq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right k (by have := Excess.mesh_pos p;positivity)
  have b : μ p≤(g.side i).r x := a.active _ j
  have u := Excess.mesh_pos p
  have v := g.cp
  have o : 0<(g.side i).r x := u.trans_le b
  have z : M*beat (g.side i)/(g.side i).r x^2≤C*μ p := by
    rw [div_le_iff₀ (by positivity)]
    exact l.trans ((show C*μ p^3=C*μ p*μ p^2 by ring).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le b _) (by positivity)))
  refine ⟨t.cu.trans ((div_le_div_of_nonneg_right l o.le).trans (cube_over u v.le b)),
    t.cv.trans z,t.ru.trans z,t.rv.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact l.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le b _) v.le)

end Budget

end

/-! ## Stress varies by at most the cutoff scale on the remaining arc -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
theorem complex_step {X Y V W : ℂ} (i : ‖X-V‖≤s) (j : ‖Y-W‖≤s) (b : ‖V-W‖≤t) :
    ‖X-Y‖≤2*s+t := by
  rw [show X-Y=X-V+(V-W)-(Y-W) by abel]
  exact (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add i b)) j).trans_eq
    (by ring))

namespace Budget
variable (g : Budget p C)
include g

theorem movement (i : e^2=1) (l : Lift (g.side i) X φ) (a : X≤π/2)
    (b : x ∈ Icc (stopAngle p C) X) :
    let d := g.side i
    ‖d.V x-d.V (stopAngle p C)‖≤122*C^2*μ p := by
  let d := g.side i
  let t := stopAngle p C
  have e₀ := g.cp
  have w := Excess.mesh_pos p
  have v : 0<t := g.angle_pos
  have j (s : ℝ) (k : s∈Icc t x) : s∈Icc 0 X :=
    ⟨v.le.trans k.1,k.2.trans b.2⟩
  have u : ∀ s ∈ Icc t x, ∃ y, HasDerivAt (fun z => d.V z-d.CV φ z) y s ∧ ‖y‖≤2*C := by
    intro s k
    have m : ‖d.force s‖≤C := ((g.central i).limited.force _).trans g.force
    refine ⟨_,l.adjusted_V (j _ k),(norm_sub_le ..).trans ?_⟩
    rw [norm_neg]
    exact (add_le_add m (g.factors i l (j _ k)).2.2.2).trans_eq (by ring)
  have h := rise b.1 u
  have r (s : ℝ) (k : s∈Icc t x) : ‖d.V s-(d.V s-d.CV φ s)‖≤C*μ p := by
    rw [sub_sub_cancel]
    exact (g.factors i l (j _ k)).2.1
  refine (complex_step (r x (right_mem_Icc.mpr b.1)) (r t (left_mem_Icc.mpr b.1)) h).trans ?_
  have y : C≤C^2 := by nlinarith only [g.large]
  change 2*(C*μ p)+2*C*(x-stopAngle p C)≤_
  linarith only [mul_le_mul_of_nonneg_left (small_width g.toStage (b.2.trans a)) e₀.le,
    mul_le_mul_of_nonneg_right y w.le]

end Budget

theorem axis_reversal (f : Stage p C) (i : e^2=1) :
    |((f.side i).U 0).im|=|axis p| := by
  rw [f.start,axis]
  rcases cases_sign i with rfl|rfl <;> simp

theorem upper_cosine (f : Stage p C) (j : x∈Icc (stopAngle p C) (π/2)) :
    |cos x|≤30*C*μ p := by
  have m := Real.cos_nonneg_of_mem_Icc (show x∈Icc (-(π/2)) (π/2) from
    ⟨by linarith only [pi_pos,f.angle_pos,j.1],j.2⟩)
  rw [abs_of_nonneg m,←f.stop_cos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi f.angle_pos.le (by linarith only [pi_pos,j.2]) j.1

theorem stop_axis (f : Stage p C) (i : e^2=1) :
    |axis p|≤(f.side i).r (stopAngle p C)+35*C^2*μ p := by
  let t := stopAngle p C
  let d := f.side i
  have a := Excess.mesh_pos p
  have b := f.cp
  have l : ‖d.V t-vel0 (d.U 0) t‖≤5*C*μ p :=
    (f.basic i f.angle_lt f.stop_cos.ge f.angle_pos (right_mem_Icc.mpr f.angle_pos.le)).1
  rw [norm_sub_rev] at l
  have o : |axis p| *sin t≤d.r t+5*C*μ p := by
    have m := (Complex.abs_im_le_norm (vel0 (d.U 0) t)).trans
      (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans l))
    rw [Dial.V_norm] at m
    simp only [vel0,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,mul_zero,
      zero_add,zero_sub,abs_neg,abs_mul,Complex.ofReal_re] at m
    rw [abs_of_nonneg (show 0≤sin t from quarter_sin f.angle_pos.le f.angle_lt)] at m
    rwa [←axis_reversal f i]
  have u : 1-sin t≤30*C*μ p := (sin_gap_linear f.angle_pos.le f.angle_lt).trans_eq f.stop_cos
  have v := mul_le_mul (ell_axis f) u (sub_nonneg.mpr (sin_le_one _)) b.le
  change |axis p|≤d.r t+_
  linarith only [v,o,mul_le_mul_of_nonneg_right (show C≤C^2 by nlinarith only [f.large]) a.le]

end

/-! ## Extend both arcs up to a common last angle whenever the transverse offset matters -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}
def Guard (f : Stage p C) (i : e^2=1) (X : ℝ) :=
  ∀ x ∈ Icc 0 X, C*μ p≤(f.side i).r x

theorem guard_stop (f : Stage p C) (i : e^2=1) : Guard f i (stopAngle p C) := by
  intro x j
  have c := f.cp
  have s := Excess.mesh_pos p
  linarith only [radius_floor f i j,show 0<C*μ p by positivity]

theorem Guard.active (k : Guard f i X) (j : x∈Icc 0 X) : (f.side i).κ≤(f.side i).r x :=
  (le_mul_of_one_le_left (Excess.mesh_pos p).le f.large).trans (k _ j)

theorem Guard.clock (k : Guard f i X) (v : 0<X) : ∃ φ, Lift (f.side i) X φ :=
  Excess.lift v (fun _ j => k.active j)

namespace Budget
variable (g : Budget p C)
include g

theorem major (i : e^2=1) (a : X≤π/2) (b : x∈Icc (stopAngle p C) X)
    (h : Guard g.toStage i X) : |axis p|≤(g.side i).r x+157*C^2*μ p := by
  obtain ⟨φ,k⟩ := h.clock (g.angle_pos.trans_le (b.1.trans b.2))
  have d := g.movement i k a b
  have w := (norm_sub_norm_le ((g.side i).V (stopAngle p C)) ((g.side i).V x))
  dsimp only at d
  rw [norm_sub_rev] at d
  rw [Dial.V_norm,Dial.V_norm] at w
  linarith only [stop_axis g.toStage i,w.trans d]

theorem extend (i : e^2=1) (q : 158*C^2*μ p< |axis p|) :
    Guard g.toStage i (π/2) := by
  by_contra! b
  unfold Guard at b
  push Not at b
  obtain ⟨x,j,l⟩ := b
  obtain ⟨y,k,m,h⟩ := first_low (g.side i).r_c ⟨x,j,l.le⟩
  have v := Excess.mesh_pos p
  have r := g.cp
  have a : stopAngle p C<y := by
    by_contra! f
    linarith only [m,radius_floor g.toStage i ⟨k.1,f⟩,show 0<C*μ p by positivity]
  have e := g.major i k.2 (right_mem_Icc.mpr a.le) (h.resolve_left (g.angle_pos.trans a).ne)
  have u := mul_le_mul_of_nonneg_right (show C≤C^2 by nlinarith only [g.large]) v.le
  linarith only [q,e,m,u]

end Budget

structure Span (p : Profile) (C X : ℝ) : Prop extends Budget p C where
  start : stopAngle p C≤X
  stop : X≤π/2
  live : ∀ {e : ℝ} (i : e^2=1), Guard toStage i X
  full : X=π/2 ∨ |axis p|≤158*C^2*μ p

theorem Budget.span (g : Budget p C) : ∃ X, Span p C X := by
  rcases le_or_gt |axis p| (158*C^2*μ p) with a|a
  · exact ⟨_,g,le_rfl,g.angle_lt.le,fun i => guard_stop _ i,.inr a⟩
  exact ⟨_,g,g.angle_lt.le,le_rfl,fun i => g.extend i a,.inl rfl⟩

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.radius_floor
#print axioms ClosedSimilarity.Limits.Remainders.rise
#print axioms ClosedSimilarity.Limits.Remainders.Budget.factors
#print axioms ClosedSimilarity.Limits.Remainders.Budget.movement
#print axioms ClosedSimilarity.Limits.Remainders.stop_axis
#print axioms ClosedSimilarity.Limits.Remainders.Budget.major
#print axioms ClosedSimilarity.Limits.Remainders.Budget.extend
#print axioms ClosedSimilarity.Limits.Remainders.Budget.span
