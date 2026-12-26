import SolitonClassification.NearMinimum.RadialDistance

/-! # Normalized radial responses from the two physical cuts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

variable {w' z' : Family} {τ V L : ℝ}

variable {L' θ θ' : ℝ}

variable {n : ℕ} {H D : ℝ}
def radiusGap (d R : ℕ → ℝ) (w z : Family) (n : ℕ) := (z.R n/R n-w.R n/R n)/d n
def pitchGap (d R : ℕ → ℝ) (w z : Family) (n : ℕ) :=
  (respeed R z.b n-respeed R w.b n)/d n

theorem Charge.sub (u : Charge R w z (φ n) H) :
    Charge (R ∘ φ) (w.sub φ) (z.sub φ) n H :=
  ⟨u.radius,u.spin,u.capped⟩

theorem Maximal.extract (m : Maximal d R w z w' z') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U V K,
      Tendsto (radiusGap d R w z ∘ φ) atTop (𝓝 U) ∧
      Tendsto (radiusGap d R w' z' ∘ φ) atTop (𝓝 V) ∧
      Tendsto (pitchGap d R w z ∘ φ) atTop (𝓝 K) := by
  let x := fun n => (radiusGap d R w z n,radiusGap d R w' z' n,pitchGap d R w z n)
  have u : ∀ᶠ n in atTop, x n∈Metric.closedBall 0 1 := by
    filter_upwards [m.positive,m.plus,m.minus] with n i a b
    have p := (bound_iff (H:=1) i).mp (by simpa using a : Charge R w z n (1*d n))
    have q := (bound_iff (H:=1) i).mp (by simpa using b : Charge R w' z' n (1*d n))
    rw [Metric.mem_closedBall,dist_zero_right]
    simp only [x,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨p.1,q.1,p.2.1⟩
  obtain ⟨⟨U,V,K⟩,_,j,i,h⟩ := (isCompact_closedBall _ _).tendsto_subseq' u.frequently
  exact ⟨j,i,U,V,K,h.fst_nhds,h.snd_nhds.fst_nhds,h.snd_nhds.snd_nhds⟩

theorem Config.aligned (f : Config R w σ q B) (g : Config R z σ q B)
    (i : ∀ᶠ n in atTop, 0<d n) (c : ∀ᶠ n in atTop, Charge R w z n (d n))
    (u : Tendsto (radiusGap d R w z) atTop (𝓝 U))
    (k : Tendsto (pitchGap d R w z) atTop (𝓝 K)) :
    Aligned d R w z σ q B U K := by
  refine ⟨⟨f.toDepart,g.toDepart,⟨f.star,Vary.of_real f.ratio g.ratio u⟩,
    ⟨f.star,f.dilation,g.dilation,f.unit.and g.unit,Vary.of_real f.pitch g.pitch k⟩⟩,?_⟩
  filter_upwards [i,c] with n p l
  exact ((bound_iff (H:=1) p).mp (by simpa using l : Charge R w z n (1*d n))).2.2

theorem Twins.normalize (f : Twins R w w' σ τ q B) (g : Twins R z z' σ τ q B)
    (h : ∀ᶠ n in atTop, ¬Same w z n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d U V K,
      Normalized d (R ∘ φ) (w.sub φ) (z.sub φ) (w'.sub φ) (z'.sub φ) σ τ q B U V K := by
  have p := f.maximal g h
  obtain ⟨j,i,U,V,K,a,b,c⟩ := p.extract
  have t := i.tendsto_atTop
  have k := i.tendsto_atTop.eventually p.positive
  have e := f.sub t
  have l := g.sub t
  have x : pitchGap (distance R w z w' z') R w' z'=pitchGap (distance R w z w' z') R w z := by
    funext n
    rw [pitchGap,pitchGap,f.common,g.common]
  refine ⟨j,i,_,U,V,K,⟨e.plus.aligned l.plus k ((t.eventually p.plus).mono fun _ r => r.sub) a c,
    e.minus.aligned l.minus k ((t.eventually p.minus).mono fun _ r => r.sub) b ?_,e.gluing,l.gluing⟩,k,t.eventually p.active⟩
  rw [←x] at c
  exact c

end Compare
end Passage

end

/-! ## A normalized response for any two distinct pairs of radial candidates -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

variable {w' z' : Family} {τ V L : ℝ}

variable {L' θ θ' : ℝ}

variable {n : ℕ} {H D : ℝ}
/-- These are the data needed when the comparison reaches the oscillating
part. No independent differentiability in any shooting parameter is assumed. -/
structure Contrast (d R : ℕ → ℝ) (w z w' z' : Family)
    (σ τ q B U V K θ θ' L L' : ℝ) : Prop
    extends Normalized d R w z w' z' σ τ q B U V K where
  turning : Vary d w.angle z.angle θ L
  returning : Vary d w'.angle z'.angle θ' L'
  different : ¬(U=0 ∧ V=0 ∧ K=0 ∧ L=L')

theorem Contrast.sub (p : Contrast d R w z w' z' σ τ q B U V K θ θ' L L')
    (i : Tendsto φ atTop atTop) :
    Contrast (d ∘ φ) (R ∘ φ) (w.sub φ) (z.sub φ) (w'.sub φ) (z'.sub φ)
      σ τ q B U V K θ θ' L L' :=
  ⟨p.toNormalized.sub i,p.turning.sub i,p.returning.sub i,p.different⟩

theorem Twins.contrast (f : Twins R w w' σ τ q B) (g : Twins R z z' σ τ q B)
    (h : ∀ᶠ n in atTop, ¬Same w z n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d U V K θ θ' L L',
      Contrast d (R ∘ φ) (w.sub φ) (z.sub φ) (w'.sub φ) (z'.sub φ)
        σ τ q B U V K θ θ' L L' := by
  obtain ⟨j,i,d,A,D,K,p⟩ := f.normalize g h
  obtain ⟨k,l,x,y,a,b,u,v,m⟩ := p.response
  exact ⟨_,i.comp l,_,A,D,K,x,y,a,b,p.sub l.tendsto_atTop,u,v,m⟩

end Compare
end Passage

end

/-! ## The radial response assumptions follow from the physical cut theorem -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage


variable {N : ℕ → ℕ}
def stars (N : ℕ → ℕ) (n : ℕ) := star (N n)

theorem CutPair.twins (c : CutPair P Y W y f r v w σ τ q u j)
    (a : q<ρ) (m : ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1)
    (d : ∀ᶠ n in atTop, labels P u j n=N n) :
    Compare.Twins (stars N) (family P y 1 u) (family P y (-1) j) σ τ q (limitB σ τ) := by
  obtain ⟨l,k,h⟩ := c.radial_problems a
  have e : Tendsto (stars N) atTop atTop := c.higher.congr'
    (d.mono fun _ i => congrArg star i)
  have b : Tendsto (Compare.respeed (stars N) (fun n => (P n).b)) atTop (𝓝 (limitB σ τ)) := by
    refine c.pitch_limit.congr' ?_
    filter_upwards [d] with n i
    rw [i,rotation,delta,Real.rpow_neg (star_nonneg _),div_inv_eq_mul]
    rfl
  have p (k : Fin 4) := c.parameters.apply_nhds k
  refine ⟨⟨l,e,?_,b,m⟩,⟨k,e,?_,b,m⟩,Eventually.of_forall (fun n => ⟨_,h n⟩),rfl⟩
  · refine (p 0).congr' ?_
    filter_upwards [d] with n i
    simp only [labels] at i
    simp only [unknowns,i];rfl
  refine (p 1).congr' ?_
  filter_upwards [d] with n i
  simp only [labels] at i
  simp only [unknowns,i];rfl

/-- A sequence with both cuts on one fixed signed sheet, labelled only
by the number of zeros on the oscillating part. -/
structure Sheet (P : ℕ → Profile) (y u j : ℕ → ℝ) (σ τ q : ℝ) (N : ℕ → ℕ) : Prop where
  cut : ∃ Y W f r v w, CutPair P Y W y f r v w σ τ q u j
  small : q<ρ
  unit : ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1
  count : ∀ᶠ n in atTop, labels P u j n=N n

namespace Sheet
variable (p : Sheet P y u j σ τ q N)
include p

theorem sub (a : Tendsto φ atTop atTop) :
    Sheet (P ∘ φ) (y ∘ φ) (u ∘ φ) (j ∘ φ) σ τ q (N ∘ φ) := by
  obtain ⟨_,_,_,_,_,_,c⟩ := p.cut
  exact ⟨⟨_,_,_,_,_,_,c.sub a⟩,p.small,a.eventually p.unit,a.eventually p.count⟩

theorem twins :
    Compare.Twins (stars N) (family P y 1 u) (family P y (-1) j) σ τ q (limitB σ τ) := by
  obtain ⟨_,_,_,_,_,_,c⟩ := p.cut
  exact c.twins p.small p.unit p.count

theorem many : Tendsto N atTop atTop := by
  obtain ⟨_,_,_,_,_,_,c⟩ := p.cut
  exact c.many.congr' p.count

end Sheet
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Maximal.extract
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Twins.normalize
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Twins.contrast
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.twins
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Sheet.twins
