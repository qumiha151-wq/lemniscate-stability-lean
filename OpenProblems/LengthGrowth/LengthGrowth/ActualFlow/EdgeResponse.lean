import LengthGrowth.ActualFlow.RowsMaximal

/-! Record separately the weighted spatial jet and the weighted time
derivative. Both are bounded real-linear operators on positive-time data.
The distributional equation is imposed across time zero, with no jump. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

open scoped ContDiff
variable {V : Submodule ℂ Jet}

def readJet (V : Submodule ℂ Jet) (i : Fin 5) : V →L[ℂ] H :=
  (ContinuousLinearMap.proj i).comp V.subtypeL

def Weak (u v : ℝ → H) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ t, deriv φ t • u t) = -(∫ t, φ t • v t)

def data (g : Forcing) : ℝ → H := (Ioi (0:ℝ)).indicator ⇑g

structure Response (A : V →L[ℂ] H) (η : ℝ) (g : Forcing) (p : Time V) (q : Time H) : Prop where
  real : ∀ᵐ t ∂volume, ∀ i : Fin 5, realH ((p t).val i) = (p t).val i
  rhs : ∀ᵐ t ∂volume, q t = data g t + A (p t)
  weak : Weak (fun t => (p t).val 0) (fun t => q t + η • (p t).val 0)

def Solves (A : V →L[ℂ] H) (η : ℝ) : Prop :=
  ∃ (P : Forcing →L[ℝ] Time V) (Q : Forcing →L[ℝ] Time H),
    ∀ g : Forcing, (∀ᵐ t ∂half, realH (g t) = g t) → Response A η g (P g) (Q g)

theorem solve [CompleteSpace V] (A : V →L[ℂ] H) (η : ℝ) (R : V →L[ℝ] V)
    (hr : ∀ d i, (R d).val i = realH (d.val i)) (ha : ∀ d, realH (A d) = A (R d))
    (T : Time H →L[ℂ] Time V) (ht : ∀ g : Time H, Weak (fun t => (T g t).val 0)
      (fun t => g t + A (T g t) + η • (T g t).val 0)) :
    Solves A η := by
  obtain ⟨Z,_,hz⟩ := zero_extension H
  let P := (R.compLpL 2 volume).comp ((T.comp Z).restrictScalars ℝ)
  let Q := Z.restrictScalars ℝ + ((A.compLpL 2 volume).restrictScalars ℝ).comp P
  refine ⟨P,Q,fun g hg => ?_⟩
  let f := Z g
  let u := T f
  have hf := extend_real g f hg (hz g)
  have ep : ⇑(P g) =ᵐ[volume] fun t => R (u t) := R.coeFn_compLp u
  have eq : ∀ᵐ t ∂volume, Q g t = f t + A (P g t) := by
    filter_upwards [Lp.coeFn_add f (A.compLp (P g)),A.coeFn_compLp (P g)] with t ht he
    change (f + A.compLp (P g)) t = _
    rw [ht,Pi.add_apply,he]

  constructor
  · filter_upwards [ep] with t h
    intro i
    rw [h,hr,realH_realH]
  · filter_upwards [eq,hz g] with t he hz'
    exact he.trans (congrArg (· + A (P g t)) hz')
  · intro φ hφ hc
    have h₀ : MemLp (fun t => (u t).val 0) 2 volume := (readJet V 0).comp_memLp' (Lp.memLp u)
    have h₁ := integrable_test h₀ (hφ.continuous_deriv (by simp)) hc.deriv
    have h₂ : Integrable (fun t => φ t • (f t + A (u t) + η • (u t).val 0)) volume :=
      integrable_test (((Lp.memLp f).add (A.comp_memLp' (Lp.memLp u))).add
        (h₀.const_smul η)) hφ.continuous hc
    have e := congrArg realH (ht f φ hφ hc)
    rw [map_neg,← realH.integral_comp_comm h₁,← realH.integral_comp_comm h₂] at e
    refine Eq.trans ?_ (e.trans ?_)
    · apply integral_congr_ae
      filter_upwards [ep] with t ht'
      rw [ht',hr,map_smul]

    · congr 1
      apply integral_congr_ae
      filter_upwards [hf,ep,eq] with t hr' hp hq
      change realH (φ t • (f t + A (u t) + η • (u t).val 0)) = _
      rw [map_smul,map_add,map_add,map_smul,hr',ha,hq,hp,hr]

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.solve
