import SolitonClassification.MomentTangent

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

abbrev Sequence := ℕ → ℝ → ℂ

def hom (a b x : ℂ) := a*x+b

/-- Convergence with moving parameter. This follows from ordinary
joint continuity of the position at every initial point. -/
structure Close (c : ClosedUnitFrenetCurve) (Y : Sequence) : Prop where
  period : ∀ n, Function.Periodic (Y n) c.period
  tends : ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {u : ℕ → ℝ} {s : ℝ},
    Tendsto u atTop (𝓝 s) → Tendsto (fun n => Y (φ n) (u n)) atTop (𝓝 (pos c s))

def Copies (K : Set ℂ) (Y : Sequence) (a b : ℕ → ℂ) : Prop :=
  ∀ n, Set.range (Y n) = hom (a n) (b n) '' K

variable {c : ClosedUnitFrenetCurve} {Y : Sequence}
  {a b : ℕ → ℂ} {K : Set ℂ}

theorem compact_parameters {Z : ℝ → ℂ} {x : ℂ} {L : ℝ}
    (p : Function.Periodic Z L) (l : 0<L) (e : x∈Set.range Z) :
    ∃ s∈Icc (0:ℝ) L, Z s=x := by
  obtain ⟨u,rfl⟩ := e
  obtain ⟨s,h,v⟩ := p.exists_mem_Ico₀ l u
  exact ⟨s,⟨h.1,h.2.le⟩,v.symm⟩

theorem compact_image (c : ClosedUnitFrenetCurve) :
    IsCompact (Set.range (pos c)) := by
  have e : Set.range (pos c)= pos c '' Icc 0 c.period := by
    exact Subset.antisymm (fun _ h => compact_parameters (pos_periodic c) c.period_pos h)
      (Set.image_subset_range _ _)
  rw [e]
  exact isCompact_Icc.image (pos_cont c)

theorem Close.subseq (h : Close c Y) {φ : ℕ → ℕ} (s : StrictMono φ) : Close c (Y ∘ φ) :=
  ⟨fun _ => h.period _,fun d => h.tends (s.comp d)⟩

theorem Close.point (h : Close c Y) (s : ℝ) :
    Tendsto (fun n => Y n s) atTop (𝓝 (pos c s)) :=
  h.tends strictMono_id (u:=fun _ => s) tendsto_const_nhds

theorem Copies.pull (w : Copies K Y a b) (h : Close c Y) {p : ℂ} (hp : p∈K) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ Icc 0 c.period) ∧ ∀ n, Y n (x n)=a n*p+b n := by
  have g (n) : a n*p+b n ∈ Set.range (Y n) := by
    rw [w n]
    exact ⟨p,hp,rfl⟩
  choose x s k using fun n => compact_parameters (h.period n) c.period_pos (g n)
  exact ⟨x,s,k⟩

theorem Copies.push (w : Copies K Y a b) (s : ℝ) :
    ∃ y : ℕ → ℂ, (∀ n, y n∈K) ∧ ∀ n, Y n s=a n*y n+b n := by
  have g (n) : Y n s∈hom (a n) (b n) '' K := by
    rw [←w n]
    exact Set.mem_range_self _
  choose y t d using fun n => (Set.mem_image _ _ _).mp (g n)
  exact ⟨y,t,fun n => (d n).symm⟩

theorem Copies.subseq (w : Copies K Y a b) (φ : ℕ → ℕ) :
    Copies K (Y ∘ φ) (a ∘ φ) (b ∘ φ) := fun n => w (φ n)

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.compact_image
#print axioms ClosedSimilarity.ShapeMoments.Images.Close.subseq
#print axioms ClosedSimilarity.ShapeMoments.Images.Copies.pull
#print axioms ClosedSimilarity.ShapeMoments.Images.Copies.push
