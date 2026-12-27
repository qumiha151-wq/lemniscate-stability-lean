import LengthGrowth.LongChords.ClockDisplacement

/-! # Physical descent even when the right inverse has jumps -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

def physical (ρ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (t : ℝ) := Y (ρ t)

theorem period_zero (p : 0<P) (i : Continuous f) (j : Function.Periodic f P)
    (l : Phase.normSq P f≤0) (x) : f x=0 := by
  by_contra h
  have y : Function.Periodic (fun x => f x^2) P := fun x => congrArg (·^2) (j x)
  have q := lt_add_of_pos_right x p
  have k := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt q
    (continuousOn_const (c:=(0:ℝ))) (i.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨x,left_mem_Icc.mpr q.le,sq_pos_of_ne_zero h⟩
  change (∫ _ in x..x+P,(0:ℝ))<∫ t in x..x+P,f t^2 at k
  rw [intervalIntegral.integral_zero,y.intervalIntegral_add_eq _ 0,zero_add] at k
  exact k.not_ge l

theorem compact_descent (w : Selection T τ ρ) (i : ContinuousOn f (inside T τ))
    (k : ∀ s∈inside T τ,f (ρ (τ s))=f s) : ContinuousOn (fun t => f (ρ t)) (Ioo 0 T) := by
  apply Metric.continuousOn_iff.mpr
  intro t h ε u
  by_contra! j
  choose x a b c using fun n => j _ (step_pos n)
  have e : Tendsto x atTop (𝓝 t) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (b n).le) (step_right.mono_right nhdsWithin_le_nhds))
  obtain ⟨s,y,v,r,l⟩ := isCompact_Icc.tendsto_subseq (x:=fun n => ρ (x n)) (fun _ => w.val _)
  have z := (w.scale.cont s y).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨l,Eventually.of_forall fun _ => w.val _⟩)
  have q : τ s=t := tendsto_nhds_unique z ((e.comp r.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (w.right _ (Ioo_subset_Icc_self (a (v n)))).symm))
  have g : s∈inside T τ := ⟨y,q.symm ▸ h⟩
  have m := (i s g).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨l,Eventually.of_forall fun n => w.within (a (v n))⟩)
  have p := k s g
  rw [q] at p
  have d : ε≤dist (f s) (f (ρ t)) :=
    ge_of_tendsto (m.dist tendsto_const_nhds) (Eventually.of_forall fun n => c (v n))
  rw [p,dist_self] at d
  exact u.not_ge d

namespace ClockPosition
variable (path : ClockPosition T P H τ Y W)
include path

theorem fibre (r : s∈inside T τ) (v : t∈inside T τ) (e : τ s=τ t) : Y s=Y t := by
  wlog h : s≤t generalizing s t
  · exact (this v r e.symm (le_of_not_ge h)).symm
  have k := path.clock_motion r v h
  rw [e,sub_self,mul_zero] at k
  have l := path.space s r
  have j := path.space t v
  exact funext fun x => (sub_eq_zero.mp (period_zero path.period (j.1.sub l.1)
    (j.2.1.sub l.2.1) k x)).symm

theorem descend (w : Selection T τ ρ) (r : s∈inside T τ) : physical ρ Y (τ s)=Y s :=
  path.fibre (w.within r.2) r (w.right _ (Ioo_subset_Icc_self r.2))

theorem continuous (w : Selection T τ ρ) (x) :
    ContinuousOn (fun t => physical ρ Y t x) (Ioo 0 T) :=
  compact_descent w (path.time x) fun _ i => congrFun (path.descend w i) x

end ClockPosition

end Balance
end Material
end Recovery

end

/-! ## Absolute continuity from the two time increments -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

theorem Selection.variation (w : Selection T τ ρ)
    {E : ℕ × (ℕ → ℝ × ℝ)} (i : E∈AbsolutelyContinuousOnInterval.disjWithin a b) :
    ∑ n ∈ Finset.range E.1,dist (ρ (E.2 n).1) (ρ (E.2 n).2) ≤ 1 := by
  let j := fun n => uIoc (ρ (E.2 n).1) (ρ (E.2 n).2)
  have u : (↑(Finset.range E.1) : Set ℕ).PairwiseDisjoint j := by
    intro n k m r h
    have z : Disjoint (uIoc (E.2 n).1 (E.2 n).2) (uIoc (E.2 m).1 (E.2 m).2) := i.2 k r h
    change Disjoint (j n) (j m)
    unfold j uIoc
    rw [Ioc_disjoint_Ioc]
    have g := w.mono (Ioc_disjoint_Ioc.mp z)
    simpa only [w.mono.map_min,w.mono.map_max] using g
  have e (n) : dist (ρ (E.2 n).1) (ρ (E.2 n).2)=volume.real (j n) := by
    unfold j
    rw [Real.dist_eq,Measure.real,Real.volume_uIoc,ENNReal.toReal_ofReal (abs_nonneg _),abs_sub_comm]
  have l : (⋃ n∈Finset.range E.1,j n) ⊆ Ioc (0:ℝ) 1 := by
    refine iUnion₂_subset fun n _ => Ioc_subset_Ioc ?_ ?_
    · exact le_min (w.val _).1 (w.val _).1
    exact max_le (w.val _).2 (w.val _).2
  simp_rw [e]
  rw [←measureReal_biUnion_finset u (fun _ _ => measurableSet_uIoc)
    (fun n _ => by unfold j;rw [Real.volume_uIoc];exact ENNReal.ofReal_ne_top)]
  simpa using measureReal_mono (μ:=volume) l (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)

theorem metric_young (p : 0<ε) (d : 0≤D) (k : x^2≤D*y*z) (h : 0≤y) (l : 0≤z) :
    2*ε*x≤D*y+ε^2*z := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [sq_nonneg (D*y-ε^2*z),mul_le_mul_of_nonneg_left k (sq_nonneg ε)]

theorem Selection.ac (w : Selection T τ ρ) (d : 0≤D)
    (j : ∀ x∈uIcc a b,∀ y∈uIcc a b,dist (f x) (f y)^2≤D*dist x y*dist (ρ x) (ρ y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε h
  refine ⟨ε^2/(D+1),by positivity,?_⟩
  intro E k l
  have u := (lt_div_iff₀ (by positivity : 0<D+1)).mp l
  rw [mul_add,mul_one,mul_comm _ D] at u
  have v := w.variation k
  have y := mul_le_mul_of_nonneg_left v (sq_nonneg ε)
  have c : 0≤∑ n∈Finset.range E.1,dist (E.2 n).1 (E.2 n).2 :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤2*ε)
  apply lt_of_le_of_lt (b:=D*(∑ n∈Finset.range E.1,dist (E.2 n).1 (E.2 n).2)+
    ε^2*(∑ n∈Finset.range E.1,dist (ρ (E.2 n).1) (ρ (E.2 n).2)))
  · rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n r
    exact metric_young h d (j _ (k.1 n r).1 _ (k.1 n r).2) dist_nonneg dist_nonneg
  linarith only [u,c,y]

end Balance
end Material
end Recovery

end

/-! ## Absolute continuity of physical observations -/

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

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

namespace ClockPosition
variable (path : ClockPosition T P H τ Y W)
include path

theorem displacement (w : Selection T τ ρ) (i : s∈Ioo 0 T) (j : t∈Ioo 0 T) :
    Phase.normSq P (fun x => physical ρ Y t x-physical ρ Y s x)≤
      H*dist t s*dist (ρ t) (ρ s) := by
  wlog a : s≤t generalizing s t
  · have q := this j i (le_of_not_ge a)
    rw [dist_comm,dist_comm (ρ t)]
    have m (x) := sub_sq_comm (physical ρ Y s x) (physical ρ Y t x)
    simpa only [Phase.normSq,m] using q
  have q := path.clock_motion (w.within i) (w.within j) (w.mono a)
  rw [w.right _ (Ioo_subset_Icc_self j),w.right _ (Ioo_subset_Icc_self i)] at q
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr a),
    abs_of_nonneg (sub_nonneg.mpr (w.mono a)),mul_right_comm]
  exact q

theorem physical_sq (w : Selection T τ ρ) (i : s∈Ioo 0 T) :
    Phase.Sq P (physical ρ Y s) := circle_sq (path.space _ (w.within i)).1

theorem absolute (w : Selection T τ ρ) (i : a∈Ioo 0 T) (j : b∈Ioo 0 T)
    (k : Phase.Sq P φ) :
    AbsolutelyContinuousOnInterval (obs P φ (physical ρ Y)) a b := by
  have u : uIcc a b⊆Ioo 0 T := fun x h => ⟨(lt_min i.1 j.1).trans_le h.1,h.2.trans_lt (max_lt i.2 j.2)⟩
  have z : 0≤Phase.normSq P φ := by rw [←rms_sq path.period];exact sq_nonneg _
  apply w.ac (mul_nonneg path.cap z)
  intro x h y l
  have q := path.physical_sq w (u h)
  have r := path.physical_sq w (u l)
  rw [Real.dist_eq,obs,obs,sq_abs,Phase.pair_change k q r]
  apply (obs_sq path.period k (sq_sub q r)).trans
  exact (mul_le_mul_of_nonneg_left (path.displacement w (u l) (u h)) z).trans_eq (by ring)

end ClockPosition

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.fibre
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.descend
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.continuous
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Selection.variation
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Selection.ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.displacement
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.ClockPosition.absolute
