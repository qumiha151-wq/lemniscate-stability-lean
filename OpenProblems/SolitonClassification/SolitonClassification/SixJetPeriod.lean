import SolitonClassification.MarkedJetMap
import SolitonClassification.ScalarReconstructionCurve

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSimilarity.JetSampling
open ScalarReconstruction

theorem periodic_iff_one_match {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (pos : 0<a) (non : ∃x y,u.k x≠u.k y) (s P : ℝ) :
    Function.Periodic u.k P ↔ ∀j≤6,sample u (s+P) j=sample u s j := by
  constructor
  · intro hp
    have d (n : ℕ) : Function.Periodic (iteratedDeriv n u.k) P := by
      induction n with
      | zero => simpa only [iteratedDeriv_zero] using hp
      | succ n ih => rw [iteratedDeriv_succ]; exact ScalarReconstruction.periodic_deriv ih
    exact fun i _=>d i s
  · intro eqs
    have init:=support_identified_by_six_jets u pos non u (s+P) s eqs
    have same:=RadialTurns.state_unique (f:=fun r=>RadialTurns.state u (r+P)) (g:=RadialTurns.state u)
      (fun r=>(RadialTurns.state_deriv u (r+P)).comp_add_const r P) (RadialTurns.state_deriv u) (t:=s) init
    exact fun r=>congrFun (congrFun same r) 0

theorem closed_of_one_match {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (pos : 0<a) (non : ∃x y,u.k x≠u.k y) (smooth : ContDiff ℝ ∞ u.k) (s P : ℝ)
    (hp : 0<P) (same : ∀j≤6,sample u (s+P) j=sample u s j)
    (m : ℤ) (turn : (∫t in 0..P,u.k t)=m*(2*Real.pi)) :
    ∃X Y : ℝ→ℝ,ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ Function.Periodic X P ∧ Function.Periodic Y P ∧
    (∀t,deriv X t^2+deriv Y t^2=1) ∧
    (∀t,deriv X t*deriv (deriv Y) t-deriv Y t*deriv (deriv X) t=u.k t) ∧
    (∀t,deriv (deriv u.k) t+u.k t^3/2= -a*(X t*(-deriv Y t)+Y t*deriv X t)-
          b*(X t*deriv X t+Y t*deriv Y t)) := by
  have pn := (periodic_iff_one_match u pos non s P).mpr same
  have nz : ∃s,u.k s≠0 := by
    by_contra! zero
    obtain ⟨x,y,ne⟩:=non
    exact ne ((zero x).trans (zero y).symm)
  obtain ⟨X,Y,_,h⟩:=exists_closed_soliton_of_scalar_equation smooth (scalarEquation_of_periodicSupportProfile u)
    hp pn nz (by positivity) m turn
  exact ⟨X,Y,h⟩

/-- Sharpness of order six for recovering the state when the two rates are
already known. Both curves are complete with no positive-period assumption. -/
theorem fixed_rates_five_insufficient :
    ∃ u v : PeriodicSupportProfile 1 1 0, (∀n≤5,sample u 0 n=sample v 0 n) ∧
      sample u 0 6=0 ∧ sample v 0 6= -2 := by
  obtain ⟨u,hu⟩:=PhysicalFlow.realizes 1 1 ![0,0,0,0]
  obtain ⟨v,hv⟩:=PhysicalFlow.realizes 1 1 ![0,0,-1,1]
  have u2 : (![0,0,0,0]:RadialTurns.State) 2=0 := rfl
  have u3 : (![0,0,0,0]:RadialTurns.State) 3=0 := rfl
  have v2 : (![0,0,-1,1]:RadialTurns.State) 2= -1 := rfl
  have v3 : (![0,0,-1,1]:RadialTurns.State) 3=1 := rfl
  have ju (n : Fin 9) := (physical_markedJet u 0 n).symm
  have jv (n : Fin 9) := (physical_markedJet v 0 n).symm
  refine ⟨u,v,?_,?_,?_⟩
  · intro n hn
    have a:=ju ⟨n,by omega⟩
    have b:=jv ⟨n,by omega⟩
    change sample u 0 n=_ at a
    change sample v 0 n=_ at b
    rw [a,b]
    interval_cases n <;> norm_num [markedJet,markAt,hu,hv,u2,u3,v2,v3,Matrix.cons_val]
  · simpa [markedJet,markAt,hu,Matrix.cons_val] using ju 6
  · convert jv 6 using 1 <;> norm_num [markedJet,markAt,hv,v2,v3,Matrix.cons_val]

#print axioms periodic_iff_one_match
#print axioms fixed_rates_five_insufficient
end ClosedSimilarity.JetSampling
