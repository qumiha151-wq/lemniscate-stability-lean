import LengthGrowth.LongChords.CoordinateFrame

/-! # Uniform bounds for the moving frame -/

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

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}
namespace Sample
variable (a₀ : Sample P ε)

def budget (c A : ℝ) := max A (max (1/c^2) (28*A/c^4))

theorem bounds (pc : 0<c) (nc : c≤1) (la : 1≤A) (small : ε≤1)
    (reg : 4*ε*A≤c^4) (hl : a₀.len ∈ Icc c A) (hm : a₀.density.mass≤A)
    (hu : ∀ x,|a₀.u x|≤A) (he : ∀ x,bend a₀.u x≤A) (hp : ∀ x,|a₀.p x|≤A)
    (hw : ∀ x,c≤Phase.Time.radius (bend a₀.u x) (a₀.p x)) :
    a₀.Bounds c (budget c A) := by
  have big : A≤budget c A := le_max_left _ _
  refine ⟨small,pc,nc,la.trans big,hl.2.trans big,hm.trans big,?_,
    fun x => (hu x).trans big,fun x => (he x).trans big,fun x => (hp x).trans big,hw,?_⟩
  · have D : Mass.Density c A ε a₀.density.mass (a₀.arcSpeed 0)
        (a₀.density.pull 0 a₀.u) (a₀.density.pull 0 a₀.p) :=
      ⟨a₀.high,pc,nc,la,a₀.cg 0,a₀.cp.comp (a₀.density.cp 0),fun x => (a₀.gp 0 x).le,
        fun _ => hu _,fun _ => hp _,fun _ => Mass.stress_lower (hw _),
        a₀.du_label 0,a₀.mass_local 0⟩
    have p := zero_lt_one.trans_le la
    have l := D.nondegenerate (by rw [a₀.length];exact hl.1) reg
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    conv_rhs => rw [←inv_div,←one_div]
    exact one_div_le_one_div_of_le (by positivity) l
  · intro x
    apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    apply one_div_le_one_div_of_le (by positivity)
    have j := pow_le_pow_left₀ pc.le (hw x) 2
    rw [Phase.Time.radius,Real.sq_sqrt (by positivity)] at j
    exact j
end Sample
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Sample.bounds
