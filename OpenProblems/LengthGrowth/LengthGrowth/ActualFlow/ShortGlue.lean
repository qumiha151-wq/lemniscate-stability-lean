import LengthGrowth.ActualFlow.ShortGraph
import LengthGrowth.ActualFlow.TailDyadic

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

/-- The finite computation now only has to supply paths on [0,48].
The endpoint error is part of the four-coordinate readout. -/
structure FiniteArc (m : Endpoint) where
  y : V2 → ℝ → State
  deriv : ∀ v, ‖v‖ ≤ shot → ∀ s ∈ Icc (0 : ℝ) 48,
    HasDerivAt (y v) (motion (y v s)) s
  symmetry : ∀ v, ‖v‖ ≤ shot → flip (y v 0) = y v 0
  offset : ∀ v, ‖v‖ ≤ shot → readout (y v 48) = m.x v
  frequency : ∀ v, ‖v‖ ≤ shot → y v 48 4 = seedW + m.z v

private theorem recovered (y : State) : embed (y 4) (readout y) = y := by
  funext i
  fin_cases i <;> simp [embed,readout]

/-- The physical arclength 48 is rescaled to one unit only for the
junction lemma. The resulting solution uses physical arclength throughout. -/
theorem join_physical (y h : ℝ → State)
    (start : flip (y 0) = y 0)
    (finite : ∀ s ∈ Icc (0 : ℝ) 48, HasDerivAt y (motion (y s)) s)
    (meet : y 48 = h 0)
    (tail : ∀ t, 0 ≤ t → HasDerivAt h (field (h t)) t) :
    ∃ a : Profile,
      (∀ s ∈ Icc (0 : ℝ) 48, profileState a s = y s) ∧
      (∀ t, 0 ≤ t → profileState a (48+t) = h (8*t)) ∧
      ∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s) := by
  let F := fun v => (48:ℝ) • motion v
  let left := fun t : ℝ => y (48*t)
  let right := fun t : ℝ => h (384*t)
  have eq : left 1 = right 0 := by simpa [left,right] using meet
  have dl : ∀ t ∈ I, HasDerivAt left (F (left t)) t := by
    intro t ht
    have arg : 48*t ∈ Icc (0:ℝ) 48 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    apply ((finite _ arg).scomp t ((hasDerivAt_id' t).const_mul 48)).congr_deriv
    rw [mul_one]
  have dr : ∀ t : ℝ, 0 ≤ t → HasDerivAt right (F (right t)) t := by
    intro t ht
    apply ((tail (384*t) (by positivity)).scomp t
      ((hasDerivAt_id' t).const_mul 384)).congr_deriv
    unfold field
    rw [smul_smul]
    norm_num
    rfl
  obtain ⟨z,dz,sz,tz⟩ := join_step (F := F) left right eq dl dr
  let path := fun t : ℝ => z (t/384)
  have at₀ : path 0 = y 0 := by
    unfold path
    rw [zero_div,sz 0 ⟨le_rfl,zero_le_one⟩]
    simp [left]
  have dp : ∀ t : ℝ, 0 ≤ t → HasDerivAt path (field (path t)) t := by
    intro t ht
    apply ((dz (t/384) (by positivity)).scomp t ((hasDerivAt_id' t).div_const 384)).congr_deriv
    unfold F field
    rw [smul_smul]
    norm_num
    rfl
  obtain ⟨a,sa,pa⟩ := odd_extension (y := path) (by rw [at₀,start]) dp
  refine ⟨a,?_,?_,pa⟩
  · intro s hs
    rw [sa s hs.1]
    unfold path
    rw [sz _ ⟨by linarith [hs.1],by linarith [hs.2]⟩]
    unfold left
    rw [show 48*(8*s/384) = s by ring]
  · intro t ht
    rw [sa _ (by positivity)]
    unfold path
    rw [show 8*(48+t)/384 = 1+t/48 by ring, tz _ (by positivity)]
    unfold right
    rw [show 384*(t/48) = 8*t by ring]

variable {m : Endpoint}

/-- The finite family and the sharp linear dichotomy suffice for
an actual full-line profile with the short-shooting decay estimate. -/
theorem profile (p : FiniteArc m) {d : LinearData V4} (c : Sharp d)
    (A : d.A = linear seedW) (b : Boundary)
    (ker : ∀ x, b.test x = 0 → d.S x = x) :
    ∃ (a : Profile) (v : V2), ‖v‖ ≤ shot ∧
      (∀ s ∈ Icc (0 : ℝ) 48, profileState a s = p.y v s) ∧
      (∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s)) ∧
      ∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ tube*Real.exp (-t/5) := by
  obtain ⟨v,hv,h,h0,dh⟩ := attach c m b ker
  let tail := fun t : ℝ => embed (seedW + m.z v) (h (t/8))
  have eq : p.y v 48 = tail 0 := by
    unfold tail
    rw [zero_div,h0,←p.offset v hv,←p.frequency v hv,recovered]
  have de : ∀ t, 0 ≤ t → HasDerivAt tail (field (tail t)) t := by
    intro t ht
    have g := (dh (t/8) (by positivity)).2
    rw [A] at g
    exact embed_deriv g
  obtain ⟨a,sa,ta,pa⟩ := join_physical (p.y v) tail (p.symmetry v hv) (p.deriv v hv) eq de
  refine ⟨a,v,hv,sa,pa,?_⟩
  intro t ht
  rw [ta t ht]
  unfold tail
  rw [read_embed,show 8*t/8 = t by ring]
  exact (dh t ht).1

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.profile
