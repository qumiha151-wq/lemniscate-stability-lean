import SolitonClassification.Spiral.FirstCrossing

/-! # Primitive rotating expanders with pairwise finite intersections up to similarities -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open ShapeMoments.Shooting (sim)

/-- At any scale, translation, rotation or reflection there are at most
finitely many points in common. -/
def Separate (p q : Profile) :=
  ∀ (j : Bool) (z r : ℂ), (sim j z r '' range p.X ∩ range q.X).Finite

theorem distinct {p q : Profile} (f : p.a=1) (g : q.a=1)
    (u : 0 < p.b) (v : 0 < q.b) (n : p.b ≠ q.b) : Separate p q := by
  intro j z b
  by_cases d : z=0
  · refine (finite_singleton b).subset ?_
    rintro _ ⟨⟨x,_,rfl⟩,_⟩
    simp [sim,d]
  by_contra k
  obtain ⟨i,l⟩ := overlap_rates d k
  rw [f,g,one_mul] at i
  rw [i,mul_one] at l
  cases j
  · change q.b=1*p.b at l
    exact n (l.trans (one_mul _)).symm
  · change q.b=(-1)*p.b at l
    linarith only [u,v,l]

structure Crossing (w : Profile) : Prop where
  dilation : w.a = 1
  rotation : 0 < w.b
  primitive : PrimitiveZero w
  center : Twice w
  angle : angleCos w < 1
  asymmetry : ∀ z r : ℂ, (sim true z r '' range w.X ∩ range w.X).Finite

structure LimitsAtInfinity (C : ℝ) (f : ℕ → Profile) : Prop where
  amplitude : Tendsto (fun i => (f i).A) atTop atTop
  angle : Tendsto (fun i => crossingAngle (f i)) atTop (𝓝 (π/2))
  length : Tendsto (fun i => (f i).length) atTop (𝓝 Ray.diameterLength)
  vanishes : Tendsto (fun i => (f i).b) atTop (𝓝 0)
  sharp : Tendsto (fun i => (f i).b/(f i).a*(f i).A^((2:ℝ)/3))
      atTop (𝓝 (pitchConstant C))
  positive : 0 < pitchConstant C

theorem LimitsAtInfinity.sub {f : ℕ → Profile} {j : ℕ → ℕ} (l : LimitsAtInfinity C f)
    (e : Tendsto j atTop atTop) : LimitsAtInfinity C (f ∘ j) :=
  ⟨l.amplitude.comp e,l.angle.comp e,l.length.comp e,l.vanishes.comp e,l.sharp.comp e,l.positive⟩

namespace Family
variable (d : Family L A q K a b)

theorem crossings : ∀ᶠ i in atTop, Crossing (d.profile i) := by
  filter_upwards [d.first,d.transverse] with i p h
  have r : 0 < (d.profile i).b := (d.trip i).pitch d.pitch
  exact ⟨rfl,r,p.primitive,p.twice,h,reflected_finite r.ne'⟩

theorem limits (g : Inlet q p) : LimitsAtInfinity g.coefficient d.profile :=
  ⟨d.large_A,d.angle_limit,d.length_limit,d.pitch_zero,d.sharp_pitch g,g.sharp⟩

end Family

end

/-! ## An infinite sequence with pairwise finite intersections under similarities -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

theorem Family.thin (d : Family L A q K a b) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ n, Crossing (d.profile (j n))) ∧
      StrictAnti (fun n => (d.profile (j n)).b) := by
  have v : Tendsto (fun i => (d.profile i).b) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.pitch_zero,
      Eventually.of_forall (fun i => (d.trip i).pitch d.pitch)⟩
  obtain ⟨j,k,h⟩ := strictMono_subseq_of_tendsto_atTop v.inv_tendsto_nhdsGT_zero
  obtain ⟨N,m⟩ := eventually_atTop.1 (k.tendsto_atTop.eventually d.crossings)
  have a : StrictMono (fun i : ℕ => i+N) := fun _ _ l => Nat.add_lt_add_right l _
  refine ⟨fun i => j (i+N),k.comp a,fun i => m _ (Nat.le_add_left _ _),?_⟩
  intro i r g
  by_contra! e
  have w := one_div_le_one_div_of_le (m _ (Nat.le_add_left N i)).rotation e
  rw [one_div,one_div] at w
  exact (h (a g)).not_ge w

/-- An infinite collection of primitive smooth rotating zero-turn expanders
with exactly two transverse central visits. No two have an infinite overlap
even after an arbitrary similarity. -/
theorem infinitely_many :
    ∃ C : ℝ, C ≤ -1/100 ∧ ∃ f : ℕ → Profile, (∀ n, Crossing (f n)) ∧
      StrictAnti (fun n => (f n).b) ∧ Pairwise (fun i j => Separate (f i) (f j)) ∧
      LimitsAtInfinity C f := by
  obtain ⟨_,_,_,_,_,_,p,g⟩ := parameters
  obtain ⟨_,d,_⟩ := p.family g
  obtain ⟨_,u,_⟩ := d.inlet
  obtain ⟨j,k,m,l⟩ := d.thin
  refine ⟨_,u.negative,d.profile ∘ j,m,l,?_,(d.limits u).sub k.tendsto_atTop⟩
  intro i r n
  exact distinct (m i).dilation (m r).dilation (m i).rotation (m r).rotation (l.injective.ne n)

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.distinct
#print axioms ClosedSimilarity.Limits.Spiral.Family.crossings
#print axioms ClosedSimilarity.Limits.Spiral.Family.limits
#print axioms ClosedSimilarity.Limits.Spiral.Family.thin
#print axioms ClosedSimilarity.Limits.Spiral.infinitely_many
