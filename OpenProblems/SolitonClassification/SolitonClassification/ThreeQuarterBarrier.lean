import SolitonClassification.SolitonDilation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set Filter
namespace ClosedSimilarity.ThreeQuarter

abbrev State := Fin 4 → ℝ

def potential (b c : ℝ) (w : State) :=
  -c^2*(w 1*w 2+w 0^2/2*w 3+b*(w 1*w 3-w 0^2/2*w 2-w 0))+w 3-b*w 2-c*w 1

def dissipation (x y : ℝ) := (y-(x+1)/2)^2+(x-1)^2*(x+3/4)

theorem dissipation_formula (x y : ℝ) :
    dissipation x y=y^2-x^2-(x*y-1)-(y-x^3) := by unfold dissipation;ring

theorem dissipation_nonneg {x : ℝ} (hx : -(3/4)≤x) (y : ℝ) : 0≤dissipation x y :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))

theorem dissipation_zero {x y : ℝ} (hx : -(3/4)≤x) (zero : dissipation x y=0) :
    y=(x+1)/2 ∧ (x=1 ∨ x= -(3/4)) := by
  unfold dissipation at zero
  have hs:=sq_nonneg (y-(x+1)/2)
  have hp:=mul_nonneg (sq_nonneg (x-1)) (by linarith : 0≤x+3/4)
  have eq : y-(x+1)/2=0 := sq_eq_zero_iff.mp (by linarith)
  have h2 : (x-1)^2*(x+3/4)=0 := by linarith
  refine ⟨by linarith,?_⟩
  rcases mul_eq_zero.mp h2 with h|h
  · left; linarith [sq_eq_zero_iff.mp h]
  · right;linarith

theorem normalized_identity {c : ℝ} (hc : c^4=2) (k F : ℝ) :
    c^2*(F^2-k^2/2) + (1-k*F) - c*(F-k^3/2)=dissipation (k/c) (c*F) := by
  have nz : c≠0 := by rintro rfl;norm_num at hc
  have h2 : c^2*k^2/2=(k/c)^2 := by
    field_simp [nz]
    linear_combination k^2*hc
  have h3 : c*k^3/2=(k/c)^3 := by
    field_simp [nz]
    linear_combination k^3*hc
  have h4 : k/c*(c*F)=k*F := by field_simp
  rw [dissipation_formula,h4,←h2,←h3]
  ring

def point {b L : ℝ} (u : PeriodicSupportProfile 1 b L) (t : ℝ) : State :=
  ![u.k t,u.v t,u.p t,u.q t]

theorem potential_derivative {b L c : ℝ} (u : PeriodicSupportProfile 1 b L) (hc : c^4=2) (t : ℝ) :
    HasDerivAt (fun s=>potential b c (point u s)) (dissipation (u.k t/c) (c*u.force t)) t := by
  have step:=(((u.dilationStress_hasDerivAt t).add ((u.rotationStress_hasDerivAt t).const_mul b)).const_mul (-c^2)).add (u.dq t)
  have full:=(step.sub ((u.dp t).const_mul b)).sub ((u.dv t).const_mul c)
  convert! full using 1
  rw [←normalized_identity hc]
  dsimp [PeriodicSupportProfile.force]
  ring

/-- A compact invariant set for a map whose scalar potential strictly increases
off one equilibrium consists entirely of that equilibrium. -/
theorem compact_invariant_singleton {α : Type*} [TopologicalSpace α] {K:Set α} (kc : IsCompact K)
    {f : α→α} {J : α→ℝ} (cont : ContinuousOn J K) {e : α} (fix : f e=e)
    (forward : ∀x∈K,f x∈K) (back : ∀x∈K,∃y∈K,f y=x)
    (inc : ∀x∈K,x≠e → J x<J (f x)) : ∀x∈K,x=e := by
  intro x hx
  obtain ⟨l,hl,lower⟩:=kc.exists_isMinOn ⟨x,hx⟩ cont
  obtain ⟨h,hh,upper⟩:=kc.exists_isMaxOn ⟨x,hx⟩ cont
  have H : h=e := by by_contra he;exact (not_lt_of_ge (upper (forward h hh))) (inc h hh he)
  obtain ⟨p,hp,pe⟩:=back l hl
  have P : p=e := by
    by_contra pn
    have lt:=inc p hp pn
    rw [pe] at lt
    exact (not_lt_of_ge (lower hp)) lt
  have L : l=e := by simpa [P,fix] using pe.symm
  by_contra xn
  have lt:=inc x hx xn
  have a : J l≤J x := lower hx
  have z : J (f x)≤J h := upper (forward x hx)
  rw [L] at a
  rw [H] at z
  linarith

#print axioms compact_invariant_singleton
#print axioms potential_derivative
end ClosedSimilarity.ThreeQuarter
