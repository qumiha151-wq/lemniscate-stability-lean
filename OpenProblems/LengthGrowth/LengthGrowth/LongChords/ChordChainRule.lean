import LengthGrowth.LongChords.ChordVariation

/-! # Localized chord phase on the common clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

def edge (κ h : ℝ) (χ X V : ℝ → ℝ) (x) :=
  χ x*shell κ (secant h X x) (secant h V x)

def chordWeight (κ h : ℝ) (χ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s t x) :=
  χ x*coeff κ (secant h (Y₁ s) x) (secant h (Y₂ s) x)
    (secant h (Y₁ t) x) (secant h (Y₂ t) x)

def cross (κ h : ℝ) (χ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s t) :=
  adj h (chordWeight κ h χ Y₁ Y₂ s t)

theorem edge_ct (i : Continuous χ) (j : Continuous X) (l : Continuous V) (κ h) :
    Continuous (edge κ h χ X V) :=
  i.mul (shell_cont (secant_cont j h) (secant_cont l h) κ)

theorem edge_loop (i : Periodic χ) (j : Periodic X) (l : Periodic V) (κ h) :
    Periodic (edge κ h χ X V) := by
  intro x
  unfold edge
  rw [i _,Testing.periodic_secant j _ _,Testing.periodic_secant l _ _]

theorem chordWeight_ct (a : Trace C K B m₁ ν Y₁ U₁) (b : Trace C K B m₁ ν Y₂ U₂)
    (k : 0<κ) (i : Continuous χ) (h) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => chordWeight κ h χ Y₁ Y₂ z.1.1 z.1.2 z.2) := by
  have c {Y U} (a : Trace C K B m₁ ν Y U) {p : (ℝ × ℝ) × ℝ → ℝ} (j : Continuous p) :
      Continuous (fun z => secant h (Y (p z)) z.2) :=
    ((a.motion.comp (j.prodMk (continuous_snd.add continuous_const))).sub
      (a.motion.comp (j.prodMk continuous_snd))).div_const _
  have r : Continuous (fun z : (ℝ × ℝ) × ℝ => z.1.1) := continuous_fst.fst
  have l : Continuous (fun z : (ℝ × ℝ) × ℝ => z.1.2) := continuous_fst.snd
  exact (i.comp continuous_snd).mul (coeff_cont k (c a r) (c b r) (c a l) (c b l))

theorem chordWeight_loop (a : Trace C K B m₁ ν Y₁ U₁) (b : Trace C K B m₁ ν Y₂ U₂)
    (l : Periodic χ) (κ h) (s t) : Periodic (chordWeight κ h χ Y₁ Y₂ s t) := by
  intro x
  simp only [chordWeight,l _,Testing.periodic_secant (a.loop _) _ _,
    Testing.periodic_secant (b.loop _) _ _]

theorem cross_valid (a : Trace C K B m₁ ν Y₁ U₁) (b : Trace C K B m₁ ν Y₂ U₂)
    (k : 0<κ) (i : Continuous χ) (l : Periodic χ) (h) :
    crossTest (cross κ h χ Y₁ Y₂) := by
  have r := chordWeight_ct a b k i h
  exact ⟨((r.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).sub r).div_const _,
    fun s t => adj_loop (chordWeight_loop a b l κ h s t) _⟩

end Balance
end Material
end Recovery

end

/-! ## Expansion of the chord observable as two position increments -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

def observable (κ h : ℝ) (χ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  total (edge κ h χ (Y₁ s) (Y₂ s))

theorem pairDiff_chord (a : Trace C K B m₁ ν Y₁ U₁) (b : Trace C K B m₁ ν Y₂ U₂)
    (k : 0<κ) (i : Continuous χ) (l : Periodic χ) (h s t) :
    pairDiff (cross κ h χ Y₁ Y₂) Y₁ s t=
      pair (chordWeight κ h χ Y₁ Y₂ s t) (fun x => secant h (Y₁ t) x-secant h (Y₁ s) x) := by
  let f := chordWeight κ h χ Y₁ Y₂ s t
  have u : Continuous f := (chordWeight_ct a b k i h).comp
    ((continuous_const (y:=(s,t))).prodMk continuous_id)
  have v := chordWeight_loop a b l κ h s t
  have f₁ := (a.space t).continuous
  have f₂ := (a.space s).continuous
  rw [pairDiff,cross,adj_pair u f₁ v (a.loop t),adj_pair u f₂ v (a.loop s)]
  simp only [pair,mul_sub]
  exact (intervalIntegral.integral_sub ((u.mul (secant_cont f₁ h)).intervalIntegrable _ _)
    ((u.mul (secant_cont f₂ h)).intervalIntegrable _ _)).symm

theorem step_chord (a : Trace C K B m₁ ν Y₁ U₁) (b : Trace C K B m₁ ν Y₂ U₂)
    (k : 0<κ) (i : Continuous χ) (l : Periodic χ) (h) :
    Increment Y₁ Y₂ (observable κ h χ Y₁ Y₂) (cross κ h χ Y₁ Y₂) (cross κ h χ Y₂ Y₁) := by
  refine ⟨cross_valid a b k i l h,cross_valid b a k i l h,fun s t => ?_⟩
  have u {Y U V W} (a : Trace C K B m₁ ν Y U) (b : Trace C K B m₁ ν V W) :
      Continuous (fun x => chordWeight κ h χ Y V s t x*(secant h (Y t) x-secant h (Y s) x)) :=
    ((chordWeight_ct a b k i h).comp ((continuous_const (y:=(s,t))).prodMk continuous_id)).mul
      ((secant_cont (a.space t).continuous h).sub (secant_cont (a.space s).continuous h))
  have z (t) := edge_ct i (a.space t).continuous (b.space t).continuous κ h
  rw [pairDiff_chord a b k i l,pairDiff_chord b a k i l]
  unfold observable total pair
  rw [←intervalIntegral.integral_sub ((z t).intervalIntegrable _ _) ((z s).intervalIntegrable _ _),
    ←intervalIntegral.integral_add ((u a b).intervalIntegrable _ _) ((u b a).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [edge,chordWeight]
  rw [←mul_sub,shell_step k]
  ring

end Balance
end Material
end Recovery

end

/-! ## Absolute continuity and decay of the mass factor -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

theorem sqrt_cost (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) :
    AbsolutelyContinuousOnInterval (fun t => √(m₁ t)) 0 1 := by
  let L := (T+M^2).toNNReal
  let z := √(1/bound c M)
  have g := (frameAt u₁ first 0 0 (left_mem_Icc.mpr zero_le_one)).large
  have h : 0<z := Real.sqrt_pos.mpr (one_div_pos.mpr (zero_lt_one.trans_le g))
  have i : LipschitzOnWith L m₁ (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun x p y q =>
      le_of_tendsto_of_tendsto' ((v₁.clock.energy.tendsto_at p).dist
        (v₁.clock.energy.tendsto_at q)) tendsto_const_nhds
          (fun n => (ps n).lipschitz.2.dist_le_mul _ p _ q)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=((L:ℝ)/z).toNNReal)
  rw [uIcc_of_le zero_le_one]
  apply LipschitzOnWith.of_dist_le_mul
  intro x p y q
  have r := i.dist_le_mul _ p _ q
  rw [Real.dist_eq,Real.dist_eq] at r ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  have e : z≤√(m₁ x)+√(m₁ y) :=
    le_add_of_le_of_nonneg (Real.sqrt_le_sqrt (v₁.positive_mass p)) (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left e (abs_nonneg (√(m₁ x)-√(m₁ y)))).trans
  rw [←abs_of_nonneg (h.le.trans e),←abs_mul,mul_comm,←sq_sub_sq,Real.sq_sqrt (mass_limit_pos v₁ p).le,
    Real.sq_sqrt (mass_limit_pos v₁ q).le]
  exact r

theorem decay (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,t∈Ioo 0 1 → HasDerivAt m₁ (-(ν t 1)) t := by
  filter_upwards [d.mass,ae_restrict_of_ae v₁.clock.law] with t e h
  intro j
  rw [e,rateLoss,neg_sub]
  exact h j

end Balance
end Material
end Recovery

end

/-! ## The weighted chord chain rule at each common time -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

def momentum (κ h : ℝ) (χ X V : ℝ → ℝ) (x) :=
  χ x*sensitivity κ (secant h X x) (secant h V x)

def measureChord (κ h : ℝ) (χ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  √(m₁ s)*observable κ h χ Y₁ Y₂ s

def chordRate (κ h : ℝ) (χ : ℝ → ℝ) (m : ℝ) (L₁ : Field → ℝ) (X V R Z : ℝ → ℝ) :=
  (-L₁ 1)/(2*√m)*total (edge κ h χ X V)+√m*
    (action m L₁ X R (adj h (momentum κ h χ X V))+
     action m L₁ V Z (adj h (momentum κ h χ V X)))

theorem diagonal (k : 0<κ) (h χ Y₁ Y₂ s) :
    cross κ h χ Y₁ Y₂ s s=adj h (momentum κ h χ (Y₁ s) (Y₂ s)) := by
  unfold cross
  congr 1
  funext x
  rw [chordWeight,coeff_diag k,momentum]

theorem chord_ac (a : Trace C K B m₁ ν Y₁ U₁) (b : Trace C K B m₁ ν Y₂ U₂)
    (r : AbsolutelyContinuousOnInterval (fun t => √(m₁ t)) 0 1)
    (k : 0<κ) (i : Continuous χ) (l : Periodic χ) (h) :
    AbsolutelyContinuousOnInterval (measureChord κ h χ m₁ Y₁ Y₂) 0 1 :=
  r.mul ((step_chord a b k i l h).ac a b)

theorem chord_deriv (a : Trace C K B m₁ ν Y₁ U₁) (b : Trace C K B m₁ ν Y₂ U₂)
    (x : AtTime C K B m₁ ν Y₁ U₁ s) (y : AtTime C K B m₁ ν Y₂ U₂ s)
    (r : HasDerivAt m₁ (-(ν s 1)) s) (k : 0<κ) (i : Continuous χ) (l : Periodic χ) (h) :
    HasDerivAt (measureChord κ h χ m₁ Y₁ Y₂)
      (chordRate κ h χ (m₁ s) (ν s) (Y₁ s) (Y₂ s) (U₁ s) (U₂ s)) s := by
  have v := (step_chord a b k i l h).derivative a b x y
  rw [diagonal k,diagonal k] at v
  exact (r.sqrt x.row.mass.ne').mul v

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.edge_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.edge_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chordWeight_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chordWeight_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.cross_valid
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.pairDiff_chord
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.step_chord
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sqrt_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.decay
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.diagonal
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chord_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chord_deriv
