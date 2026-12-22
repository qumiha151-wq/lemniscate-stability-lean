import Migration.Carrier.Macroscopic.SeparationFamily

/-! # The same normal equation, times and length scale on matching pieces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macroscopic

section
open Wiener Evolution Reconstruction Comparison Damped Corrector TraceSpace
open Modulation Release
variable {a b A B M S L R D K η ε : ℝ} {N : ℤ} {i : ℕ}
  {X Y : ℝ → ℝ → ℂ} {φ ψ γ : ℝ → ℂ}
  {G : Cylinder a b → ℝ} {l : a ≤ b} {κ t : ℝ}

variable {k r x : ℝ}

def resize (k r : ℝ) (φ : ℝ → ℂ) (x : ℝ) := (k:ℂ)⁻¹ * φ (r*x)
def replay (k r : ℝ) (X : ℝ → ℝ → ℂ) (t : ℝ) := resize k r (X (k^4*t))

theorem resize_d (k r : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    deriv (resize k r φ) x = (k:ℂ)⁻¹ * (r:ℂ) * deriv φ (r*x) := by
  unfold resize
  rw [deriv_const_mul_field,deriv_comp_mul_left,Complex.real_smul,mul_assoc]

variable (h : 0 < k) (u : 0 < r)
include h u

theorem resize_speed (φ : ℝ → ℂ) (x : ℝ) :
    Flow.speed (resize k r φ) x = k⁻¹*r*Flow.speed φ (r*x) := by
  rw [Flow.speed,resize_d,norm_mul,norm_mul,norm_inv,Complex.norm_of_nonneg h.le,
    Complex.norm_of_nonneg u.le,Flow.speed]

theorem resize_tan (φ : ℝ → ℂ) (x : ℝ) :
    Flow.tangent (resize k r φ) x = Flow.tangent φ (r*x) := by
  rw [Flow.tangent,Flow.tangent,Flow.arcDerivative,Flow.arcDerivative,resize_d,resize_speed h u,
    mul_inv_rev,mul_smul]
  have a : (k⁻¹*r)⁻¹ • ((k:ℂ)⁻¹ * (r:ℂ) * deriv φ (r*x)) = deriv φ (r*x) := by
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_inv,
      ← mul_assoc,inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'))
        (Complex.ofReal_ne_zero.mpr u.ne')),one_mul]
  rw [a]

theorem resize_curvature (φ : ℝ → ℂ) (x : ℝ) :
    Flow.curvature (resize k r φ) x = k*Flow.curvature φ (r*x) := by
  rw [Flow.curvature,Flow.curvature,funext (resize_tan h u φ),deriv_comp_mul_left,
    Complex.real_smul,mul_left_comm,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,resize_speed h u]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

theorem resize_grad (φ : ℝ → ℂ) (x : ℝ) :
    Flow.curvatureGradient (resize k r φ) x = k^2*Flow.curvatureGradient φ (r*x) := by
  rw [Flow.curvatureGradient,Flow.curvatureGradient,Flow.arcDerivative,Flow.arcDerivative,
    funext (resize_curvature h u φ),deriv_const_mul_field,deriv_comp_mul_left,resize_speed h u]
  simp only [smul_eq_mul,mul_inv_rev,inv_inv]
  field_simp

theorem resize_force (φ : ℝ → ℂ) (x : ℝ) :
    Flow.force (resize k r φ) x = k^3*Flow.force φ (r*x) := by
  have d : Flow.curvatureSecond (resize k r φ) x = k^3*Flow.curvatureSecond φ (r*x) := by
    rw [Flow.curvatureSecond,Flow.curvatureSecond,Flow.arcDerivative,Flow.arcDerivative,
      funext (resize_grad h u φ),deriv_const_mul_field,deriv_comp_mul_left,resize_speed h u]
    simp only [smul_eq_mul,mul_inv_rev,inv_inv]
    field_simp
  rw [Flow.force,Flow.force,d,resize_curvature h u]
  ring

end

/-! ## The fourth-order clock and the converted penalty in the normal equation -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable {k r x : ℝ}

theorem replay_velocity (h : 0 < k) (X : ℝ → ℝ → ℂ) (r t x : ℝ) :
    dt (replay k r X) t x = k^3 • dt X (k^4*t) (r*x) := by
  change deriv (fun s => (k:ℂ)⁻¹ * X (k^4*s) (r*x)) t = _
  rw [deriv_const_mul_field,deriv_comp_mul_left (k^4) (fun s => X s (r*x))]
  change _ * (_ • dt X _ _) = _
  rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_pow]
  have p := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

theorem replay_defect (h : 0 < k) (u : 0 < r) (X : ℝ → ℝ → ℂ) (t x : ℝ) :
    normalDefect (replay k r X) t x = k^3 * normalDefect X (k^4*t) (r*x) := by
  change inner ℝ (Flow.normal (resize k r (X (k^4*t))) x) (dt (replay k r X) t x) +
    Flow.force (resize k r (X (k^4*t))) x = _
  rw [replay_velocity h,real_inner_smul_right,Flow.normal,resize_tan h u,resize_force h u,← mul_add]
  rfl

theorem replay_penalty (h : 0 < k) (u : 0 < r)
    (v : normalDefect X (k^4*t) (r*x) = (κ/k^2)*Flow.curvature (X (k^4*t)) (r*x)) :
    normalDefect (replay k r X) t x = κ*Flow.curvature (replay k r X t) x := by
  rw [replay_defect h u,v,replay,resize_curvature h u]
  field_simp

/-- Equations in the open interval, with arbitrary tangential velocity. -/
structure NormalPiece (r a b κ : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  closed : ∀ t ∈ Ioo a b, Function.Periodic (X t) (r*(2*π))
  space : ∀ t ∈ Ioo a b, ContDiff ℝ 4 (X t)
  speed : ∀ t ∈ Ioo a b, ∀ x, deriv (X t) x ≠ 0
  time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t
  law : ∀ t ∈ Ioo a b, ∀ x, normalDefect X t x = κ*Flow.curvature (X t) x

theorem NormalPiece.convert (h : 0 < k) (u : 0 < r)
    (m : NormalPiece r a b (κ/k^2) X) :
    NormalPiece 1 (a/k^4) (b/k^4) κ (replay k r X) := by
  have p := pow_pos h 4
  have j {t} (e : t ∈ Ioo (a/k^4) (b/k^4)) : k^4*t ∈ Ioo a b :=
    ⟨(div_lt_iff₀' p).mp e.1,(lt_div_iff₀' p).mp e.2⟩
  constructor
  · intro t e x
    simp only [replay,resize,one_mul,mul_add,m.closed _ (j e) (r*x)]
  · intro t e
    exact contDiff_const.mul ((m.space _ (j e)).comp (contDiff_const.mul contDiff_id))
  · intro t e x
    rw [replay,resize_d]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'))
      (Complex.ofReal_ne_zero.mpr u.ne')) (m.speed _ (j e) _)
  · intro t e x
    exact ((m.time _ (j e) (r*x)).comp t (differentiableAt_id.const_mul (k^4))).const_mul _
  exact fun _ e _ => replay_penalty h u (m.law _ (j e) _)

end

/-! ## All pieces in one system of physical units -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable {ν : ℂ} {α l δ η : ℝ} {n : ℕ} {P : Comparison.Sequence} {U V : ℝ → ℝ → ℂ}

def realTime (N : ℤ) (t : ℝ) := t/(zoom N)^4
def actual (N : ℤ) (X : ℝ → ℝ → ℂ) := replay (zoom N) N X

theorem actual_eq (h : 0 < N) (X : ℝ → ℝ → ℂ) (t : ℝ) :
    actual N X (realTime N t) = reduce N (X t) := by
  simp only [actual,replay,realTime,mul_div_cancel₀ _ (pow_ne_zero _ (zoom_pos h).ne')]
  funext x
  simp only [resize,reduce,zoom,Complex.ofReal_mul,Complex.ofReal_intCast]

theorem actual_zero (N : ℤ) (X : ℝ → ℝ → ℂ) : actual N X 0 = reduce N (X 0) := by
  funext x
  simp only [actual,replay,mul_zero,resize,reduce,zoom,Complex.ofReal_mul,Complex.ofReal_intCast]

theorem actual_free (h : 0 < N) (p : OrbitLaw N a 0 X) :
    NormalPiece 1 (realTime N a) 0 0 (actual N X) := by
  have b : NormalPiece N a 0 (0/(zoom N)^2) X :=
    ⟨p.closed,p.space,p.regular,p.time,fun s v x => by rw [p.free _ v,zero_div,zero_mul]⟩
  simpa only [zero_div,actual,realTime] using NormalPiece.convert (zoom_pos h) (by exact_mod_cast h : (0:ℝ)<N) b

theorem actual_second (p : NearMotion a b 1 κ X Y M) : NormalPiece 1 a b κ Y :=
  ⟨fun t e => by simpa only [Int.cast_one] using p.closed t (Ioo_subset_Icc_self e),
   fun t e => (p.space t (Ioo_subset_Icc_self e)).of_le (by decide),
   fun t e => p.speed t (Ioo_subset_Icc_self e),p.time,p.law⟩

theorem actual_first (h : 0 < N) (p : Compared 0 t N 6 (κ/(zoom N)^2) X U M) :
    NormalPiece 1 0 (realTime N t) κ (actual N U) := by
  have b : NormalPiece N 0 t (κ/(zoom N)^2) U :=
    ⟨fun s e => p.closed s (Ioo_subset_Icc_self e),
     fun s e => (p.space s (Ioo_subset_Icc_self e)).of_le (by norm_num),
     fun s e => p.speed s (Ioo_subset_Icc_self e),p.time,p.law⟩
  simpa only [zero_div,actual,realTime] using NormalPiece.convert (zoom_pos h) (by exact_mod_cast h : (0:ℝ)<N) b

/-- Three parametrized pieces in one length unit. No regularity at a joint
is asserted here. -/
structure Matching (a b S κ : ℝ) (H U V : ℝ → ℝ → ℂ) : Prop where
  history : NormalPiece 1 a 0 0 H
  early : NormalPiece 1 0 b κ U
  late : NormalPiece 1 0 S κ V
  left : U 0 = H 0
  right : V 0 = U b

theorem Continuation.matching (h : 0 < N) (f : OrbitLaw N a 0 (P N))
    (d : Continuation γ Z X U V P N t S κ δ) :
    Matching (realTime N a) (realTime N t) S κ (actual N (P N)) (actual N U) V := by
  obtain ⟨_,q⟩ := d.first
  exact ⟨actual_free h f,actual_first h q,actual_second d.last,
    by rw [actual_zero,actual_zero,d.start],by rw [actual_eq h,d.join]⟩

theorem Separated.in_units (d : Separated P γ Z X ν B α t S l δ η n)
    (c : α < 0) (p : 0 < t) :
    ∃ a b H, a < 0 ∧ 0 < b ∧ H a = initialCurve P α n ∧
      ∀ κ : ℝ, |κ| ≤ η → ∃ U V, Matching a b S κ H U V ∧
        Gap.Window ν l B δ (H a) (V S) ∧ B < Gap.gap ν (H a) (V S) / Repeat.length (H a) := by
  have h : (0:ℤ) < n := by exact_mod_cast d.positive
  have w := pow_pos (zoom_pos h) 4
  let a := realTime n (α / TwoModes.rate n)
  have e : actual n (P n) a = initialCurve P α n := actual_eq h _ _
  refine ⟨a,realTime n t,actual n (P n),
    div_neg_of_neg_of_pos (div_neg_of_neg_of_pos c (TwoModes.rate_pos h)) w,
    div_pos p w,e,?_⟩
  intro κ k
  obtain ⟨U,V,f,r⟩ := d.after κ k
  exact ⟨_,_,f.matching h d.free,by rw [e]; exact r⟩

end

end Macroscopic

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macroscopic.resize_force
#print axioms MigrationGeometry.Carrier.Macroscopic.NormalPiece.convert
#print axioms MigrationGeometry.Carrier.Macroscopic.replay_defect
#print axioms MigrationGeometry.Carrier.Macroscopic.Continuation.matching
#print axioms MigrationGeometry.Carrier.Macroscopic.Separated.in_units
