import SolitonClassification.NearMinimum.CubicDynamics

/-! # An algebra of uniform normalized difference estimates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {x y x' y' d c C K : ℝ} {s r : State} {f g : State → ℝ}

/-- A bound for two values and their normalized difference. -/
structure Size (C d x y : ℝ) : Prop where
  left : |x|≤C
  right : |y|≤C
  gap : |(y-x)/d|≤C

namespace Size

theorem nonneg (p : Size C d x y) : 0≤C := (abs_nonneg _).trans p.left

theorem mono (p : Size C d x y) (h : C≤K) : Size K d x y :=
  ⟨p.left.trans h,p.right.trans h,p.gap.trans h⟩

theorem same (d : ℝ) (h : |x|≤C) : Size C d x x :=
  ⟨h,h,by simpa using (abs_nonneg _).trans h⟩

theorem neg (p : Size C d x y) : Size C d (-x) (-y) := by
  refine ⟨by simpa using p.left,by simpa using p.right,?_⟩
  rw [show -y- -x= -(y-x) by ring,neg_div,abs_neg]
  exact p.gap

theorem add (p : Size C d x y) (q : Size K d x' y') :
    Size (C+K) d (x+x') (y+y') := by
  refine ⟨(abs_add_le ..).trans (add_le_add p.left q.left),
    (abs_add_le ..).trans (add_le_add p.right q.right),?_⟩
  rw [show y+y'-(x+x')=y-x+(y'-x') by ring,add_div]
  exact (abs_add_le ..).trans (add_le_add p.gap q.gap)

theorem mul (p : Size C d x y) (q : Size K d x' y') :
    Size (C*K+C*K) d (x*x') (y*y') := by
  have v := le_add_of_nonneg_right (a:=C*K) (mul_nonneg p.nonneg q.nonneg)
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul p.left q.left (abs_nonneg _) p.nonneg).trans v
  · rw [abs_mul]
    exact (mul_le_mul p.right q.right (abs_nonneg _) p.nonneg).trans v
  rw [show (y*y'-x*x')/d=(y-x)/d*y'+x*((y'-x')/d) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul p.gap q.right (abs_nonneg _) p.nonneg)
    (mul_le_mul p.left q.gap (abs_nonneg _) p.nonneg)

theorem inv (p : Size C d x y) (a : 0<x) (b : 0<y)
    (u : x⁻¹≤K) (v : y⁻¹≤K) : Size (max K (C*K*K)) d x⁻¹ y⁻¹ := by
  have c := (abs_of_pos (inv_pos.mpr a)).le.trans u
  have e := (abs_of_pos (inv_pos.mpr b)).le.trans v
  have k := (inv_pos.mpr a).le.trans u
  refine ⟨c.trans (le_max_left ..),e.trans (le_max_left ..),le_trans ?_ (le_max_right ..)⟩
  rw [show (y⁻¹-x⁻¹)/d= -((y-x)/d)*x⁻¹*y⁻¹ by
    rw [show y⁻¹-x⁻¹= -(y-x)*x⁻¹*y⁻¹ by field_simp;ring];ring,
    abs_mul,abs_mul,abs_neg]
  exact mul_le_mul (mul_le_mul p.gap c (abs_nonneg _) p.nonneg) e
    (abs_nonneg _) (mul_nonneg p.nonneg k)

end Size
end Cubic

end

/-! ## A compact bound and its closure properties -/

section
open Spiral PhaseOrder
namespace Cubic

variable {x y x' y' d c C K : ℝ} {s r : State} {f g : State → ℝ}

/-- A common compact bound including the denominators of the rate laws. -/
structure Close (C d : ℝ) (s r : State) : Prop where
  h : Size C d s.h r.h
  v : Size C d s.v r.v
  i : Size C d s.i r.i
  z : Size C d s.z r.z
  P : Size C d s.P r.P
  B : Size C d s.B r.B
  a : Size C d s.a r.a
  A : Size C d s.A r.A
  W : Size C d s.W r.W
  Y : Size C d s.Y r.Y
  J : Size C d s.J r.J
  left : s.Valid
  right : r.Valid
  ai : s.a⁻¹≤C ∧ r.a⁻¹≤C
  Ai : s.A⁻¹≤C ∧ r.A⁻¹≤C
  G : s.G≤C ∧ r.G≤C

def Control (C : ℝ) (f : State → ℝ) :=
  ∃ K, ∀ ⦃d s r⦄, Close C d s r → Size K d (f s) (f r)

namespace Control

theorem const (x : ℝ) : Control C (fun _ => x) :=
  ⟨|x|,fun _ _ _ _ => .same _ le_rfl⟩

theorem neg (p : Control C f) : Control C (fun s => -f s) := by
  obtain ⟨_,h⟩ := p
  exact ⟨_,fun _ _ _ e => (h e).neg⟩

theorem add (p : Control C f) (q : Control C g) : Control C (fun s => f s+g s) := by
  obtain ⟨_,h⟩ := p
  obtain ⟨_,j⟩ := q
  exact ⟨_,fun _ _ _ e => (h e).add (j e)⟩

theorem sub (p : Control C f) (q : Control C g) : Control C (fun s => f s-g s) := by
  simp only [sub_eq_add_neg]
  exact p.add q.neg

theorem mul (p : Control C f) (q : Control C g) : Control C (fun s => f s*g s) := by
  obtain ⟨_,h⟩ := p
  obtain ⟨_,j⟩ := q
  exact ⟨_,fun _ _ _ e => (h e).mul (j e)⟩

theorem pow (p : Control C f) (n : ℕ) : Control C (fun s => f s^n) := by
  induction n with
  | zero => simpa using (const (C:=C) 1)
  | succ n ih => simp only [pow_succ];exact ih.mul p

theorem div (p : Control C f) (q : Control C (fun s => (g s)⁻¹)) :
    Control C (fun s => f s/g s) := by
  simp only [div_eq_mul_inv]
  exact p.mul q

theorem quot (p : Control C f) (x : ℝ) : Control C (fun s => f s/x) :=
  p.div (g:=fun _ => x) (const _)

theorem recip (p : Control C f) (K : ℝ)
    (m : ∀ ⦃d s r⦄, Close C d s r → 0<f s ∧ 0<f r ∧ (f s)⁻¹≤K ∧ (f r)⁻¹≤K) :
    Control C (fun s => (f s)⁻¹) := by
  obtain ⟨_,h⟩ := p
  refine ⟨_,fun _ _ _ e => (h e).inv (m e).1 (m e).2.1 (m e).2.2.1 (m e).2.2.2⟩

end Control
end Cubic

end

/-! ## Bounds on inverse amplitudes and the speed of the phase -/

section
open Spiral PhaseOrder
namespace Cubic

variable {x y x' y' d c C K : ℝ} {s r : State} {f g : State → ℝ}

namespace Control
open State
variable (C : ℝ)
theorem ch : Control C State.h := ⟨C,fun _ _ _ e => e.h⟩
theorem cv : Control C State.v := ⟨C,fun _ _ _ e => e.v⟩
theorem ci : Control C State.i := ⟨C,fun _ _ _ e => e.i⟩
theorem cz : Control C State.z := ⟨C,fun _ _ _ e => e.z⟩
theorem cP : Control C State.P := ⟨C,fun _ _ _ e => e.P⟩
theorem cB : Control C State.B := ⟨C,fun _ _ _ e => e.B⟩
theorem ca : Control C State.a := ⟨C,fun _ _ _ e => e.a⟩
theorem cA : Control C State.A := ⟨C,fun _ _ _ e => e.A⟩
theorem cW : Control C State.W := ⟨C,fun _ _ _ e => e.W⟩
theorem cY : Control C State.Y := ⟨C,fun _ _ _ e => e.Y⟩
theorem cJ : Control C State.J := ⟨C,fun _ _ _ e => e.J⟩

theorem caI : Control C (fun s => s.a⁻¹) := (ca C).recip C fun _ _ _ e =>
  ⟨e.left.real,e.right.real,e.ai⟩

theorem cAI : Control C (fun s => s.A⁻¹) := (cA C).recip C fun _ _ _ e =>
  ⟨e.left.pos,e.right.pos,e.Ai⟩

theorem cAP (n : ℕ) : Control C (fun s => (s.A^n)⁻¹) := by
  simp only [←inv_pow]
  exact (cAI C).pow n

theorem ck : Control C State.k := (cz C).mul (ci C)
theorem cb : Control C State.b := (ck C).mul (cB C)
theorem cu : Control C State.u := ((ch C).pow 2).quot 2
theorem cm : Control C State.m := (cA C).pow 3
theorem cmI : Control C (fun s => s.m⁻¹) := cAP C 3
theorem cp : Control C State.p :=
  ((cv C).neg.mul (cW C)).add ((cu C).mul (cY C))

theorem cSkew : Control C State.skew := by
  unfold State.skew
  simp only [div_mul_eq_div_div]
  exact (((ch C).mul (cp C)).quot 2).div (cmI C)

theorem cG : Control C State.G :=
  ((const 1).add (((ci C).pow 3).mul (cSkew C))).recip C fun _ _ _ e =>
    ⟨e.left.phase,e.right.phase,e.G⟩

theorem cReal : Control C State.realErr := by
  have j : Control C (fun s => (1+s.a)⁻¹) := by
    refine ((const 1).add (ca C)).recip 1 ?_
    intro d s r e
    have h := e.left.real
    have l := e.right.real
    exact ⟨by positivity,by positivity,inv_le_one_of_one_le₀ (by linarith),
      inv_le_one_of_one_le₀ (by linarith)⟩
  exact (((cz C).mul (cB C)).pow 2).neg.div j

theorem cDrive : Control C (fun s => s.a*s.P*s.z^2*s.A^2) :=
  (((ca C).mul (cP C)).mul ((cz C).pow 2)).mul ((cA C).pow 2)

end Control
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Size.inv
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.pow
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.recip
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cG
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cReal
