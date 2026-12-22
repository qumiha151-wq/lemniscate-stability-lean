import Migration.Carrier.TraceSpace.CriticalProducts

/-! # A uniform critical bound for the full lower-order geometric expression -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

open Corrector.Arguments
variable {P Q Z : BaseJet a b} {F G U : Arguments → ℂ}

structure TestedData (N : ℤ) (L R δ ρ : ℝ) (W : Wiener.Field a b)
    (Z P Q : BaseJet a b) (K : ℝ) : Prop where
  slope : TripleTest N L R δ ρ W 0 Z.z P.z Q.z K
  inverse : TripleTest N L R δ ρ W 0 Z.z⁻¹ P.z⁻¹ Q.z⁻¹ K
  second : TripleTest N L R δ ρ W 1 Z.z₂ P.z₂ Q.z₂ K
  third : TripleTest N L R δ ρ W 2 Z.z₃ P.z₃ Q.z₃ K
  tangent : TripleTest N L R δ ρ W 0 Z.tangent P.tangent Q.tangent K
  penalty : TripleTest N L R δ ρ W 0 Z.penalty P.penalty Q.penalty K

def Tame (K : ℝ) (i : ℕ) (F : Arguments → ℂ) :=
  ∃ A, 0 ≤ A ∧ ∀ {a b L R δ ρ : ℝ} {N : ℤ} {W : Wiener.Field a b} {Z P Q : BaseJet a b},
    Range L R δ → star W = W → 0 ≤ ρ → TestedData N L R δ ρ W Z P Q K →
    TripleTest N L R δ ρ W i (probes F (arg Z)) (probes F (arg P)) (probes F (arg Q)) A

namespace Tame
theorem constant (v : ℂ) : Tame K 0 (fun _ => v) :=
  ⟨‖v‖,norm_nonneg _,fun h _ r _ => same h (Wiener.Bound.cap_const _ _ v) r 0⟩

theorem conjugate (p : Tame K i F) : Tame K i (fun x => conj (F x)) := by
  obtain ⟨A,m,t⟩ := p
  exact ⟨A,m,fun h e r d => (t h e r d).conjugate e⟩

theorem add (p : Tame K i F) (q : Tame K i G) : Tame K i (fun x => F x + G x) := by
  obtain ⟨A,m,t⟩ := p
  obtain ⟨B,u,s⟩ := q
  exact ⟨A+B,by positivity,fun h e r d => (t h e r d).add (s h e r d)⟩

theorem sub (p : Tame K i F) (q : Tame K i G) : Tame K i (fun x => F x - G x) := by
  obtain ⟨A,m,t⟩ := p
  obtain ⟨B,u,s⟩ := q
  exact ⟨A+B,by positivity,fun h e r d => (t h e r d).sub (s h e r d)⟩

theorem mul (p : Tame K i F) (q : Tame K j G) : Tame K (i+j) (fun x => F x * G x) := by
  obtain ⟨A,m,t⟩ := p
  obtain ⟨B,u,s⟩ := q
  exact ⟨34*A*B,by positivity,fun h e r d => (t h e r d).product h (s h e r d)⟩

theorem move (p : Tame K i F) (j : ℕ) : Tame K (i+j) F := by
  obtain ⟨A,m,t⟩ := p
  exact ⟨A,m,fun h e r d => (t h e r d).move h j⟩
end Tame

end

/-! ## Every cubic curvature term has degree three measured from the slope -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

open Corrector.Arguments
variable {P Q Z : BaseJet a b} {F G U : Arguments → ℂ}

open Modulation Release
namespace Tame

theorem scalar (h : Tame K i F) (z : ℂ) : Tame K i (fun x => z * F x) := by
  simpa only [Nat.zero_add] using (constant z).mul h

theorem real (h : Tame K i F) : Tame K i (fun x => ((F x).re : ℂ)) := by
  convert (h.add h.conjugate).scalar (1/2) using 1
  funext x
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem imag (h : Tame K i F) : Tame K i (fun x => ((F x).im : ℂ)) := by
  convert (h.sub h.conjugate).scalar (-Complex.I/2) using 1
  funext x
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  ring


theorem square (h : Tame K i F) : Tame K (i+i) (fun x => F x ^ 2) := by
  simp_rw [sq]
  exact h.mul h

theorem cube (h : Tame K i F) : Tame K (i+i+i) (fun x => F x ^ 3) := by
  simp_rw [show (3:ℕ) = 2+1 by rfl,pow_succ]
  exact h.square.mul h

theorem cubic (h : Tame K 1 F) (d : Tame K 2 G) (v : Tame K 3 U) :
    Tame K 3 (fun x => (Modulation.cubic (F x) (G x) (U x) : ℂ)) := by
  simp only [Modulation.cubic,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv]
  have a := v.imag.sub ((h.real.scalar 3).mul d.imag)
  have b := a.sub (d.real.mul h.imag)
  have c := b.add ((h.real.square.scalar 2).mul h.imag)
  exact c.add (h.imag.cube.mul (constant (2:ℂ)⁻¹))

theorem low (h : Tame K 1 F) (d : Tame K 2 G) :
    Tame K 3 (fun x => (lowerTerm (F x) (G x) : ℂ)) := by
  have a := d.sub h.square
  have b := (h.scalar (-3)).mul d
  have c := b.add (h.cube.scalar 2)
  simp only [lowerTerm,← neg_mul]
  exact h.cubic a c

end Tame

end

/-! ## Weighted changes of the speed, tangential and signed-curvature terms -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

open Corrector.Arguments
variable {P Q Z : BaseJet a b} {F G U : Arguments → ℂ}

open Modulation Release

theorem tame_parts (k : 0 ≤ K) :
    Tame K 0 principalPart ∧ Tame K 3 lowPart := by
  have d : Tame K 0 slope := ⟨K,k,fun _ _ _ h => h.slope⟩
  have e : Tame K 0 (fun p => p.slope⁻¹) := ⟨K,k,fun _ _ _ h => h.inverse⟩
  have u : Tame K 1 Arguments.second := ⟨K,k,fun _ _ _ h => h.second⟩
  have v : Tame K 2 third := ⟨K,k,fun _ _ _ h => h.third⟩
  have t : Tame K 0 tangent := ⟨K,k,fun _ _ _ h => h.tangent⟩
  have z : Tame K 0 penalty := ⟨K,k,fun _ _ _ h => h.penalty⟩
  have a : Tame K 0 (fun p => reciprocalSquare p.slope) := e.mul e.conjugate
  have h : Tame K 0 principalPart := by
    unfold principalPart
    simp only [speed_formula]
    exact a.square
  have r := (u.mul e).low (v.mul e)
  have s := h.mul ((r.scalar Complex.I).mul d)
  refine ⟨h,?_⟩
  unfold lowPart nonlinear
  simp only [div_eq_mul_inv]
  exact (s.sub ((t.mul d).move 3)).sub ((z.mul (a.mul u)).move 2)

def Prices (K A : ℝ) :=
  ∀ {a b L R δ ρ : ℝ} {N : ℤ} {W : Wiener.Field a b} {Z P Q : BaseJet a b},
    Range L R δ → star W = W → 0 ≤ ρ → TestedData N L R δ ρ W Z P Q K →
    TripleTest N L R δ ρ W 0 (coeff Z) (coeff P) (coeff Q) A ∧
    TripleTest N L R δ ρ W 3 (lower Z) (lower P) (lower Q) A

theorem prices (k : 0 ≤ K) : ∃ A, 0 ≤ A ∧ Prices K A := by
  obtain ⟨⟨A,s,p⟩,⟨B,t,q⟩⟩ := tame_parts k
  refine ⟨A+B,add_nonneg s t,?_⟩
  intro a b L R δ ρ N W Z P Q h e r d
  exact ⟨(p h e r d).enlarge h (le_add_of_nonneg_right t) r,
    (q h e r d).enlarge h (le_add_of_nonneg_left s) r⟩

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.Tame.mul
#print axioms MigrationGeometry.Carrier.TraceSpace.Tame.move
#print axioms MigrationGeometry.Carrier.TraceSpace.Tame.low
#print axioms MigrationGeometry.Carrier.TraceSpace.prices
