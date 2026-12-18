import SolitonClassification.ArcConclusion

/-! # Recognizing self-similar initial curves from unoriented snapshots

The template may change among finitely many compact sets, and the
similarities can switch between preserving and reversing orientation.
Only arbitrarily small positive observation times are required. -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace ClosedSimilarity.Extensions

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.ShapeMoments.Images
open SolitonClassification.Rotating.NormalEvolution
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {c : ClosedUnitFrenetCurve} {X Y : Position} {ι : Type}

/-- For arbitrarily small positive times one of the given images is seen.
Neither the choice of template nor the determinant sign is fixed. -/
def Seen (X Y : Position) (K : ι → Set ℂ) :=
  ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ i, Related (K i) (Set.range (position X Y t))

theorem seen_early [Finite ι] {K : ι → Set ℂ}
    (b : ∀ i, IsCompact (K i)) (u : ∀ i, (K i).Nontrivial)
    (h : Seen X Y K) : Early X Y := by
  obtain ⟨i,hi⟩ := frequently_exists.mp h
  unfold Related at hi
  obtain ⟨j,hj⟩ := frequently_exists.mp hi
  obtain ⟨t,z,all⟩ := frequently_iff_seq_forall.mp (frequently_nhdsWithin_iff.mp hj)
  have m : Continuous (mirror j) ∧ Function.Injective (mirror j) := by
    cases j
    · exact ⟨continuous_id,Function.injective_id⟩
    · exact ⟨Complex.continuous_conj,star_injective⟩
  choose a b' _ e using fun n => (all n).1
  refine ⟨t,fun n => (all n).2,z,mirror j '' K i,a,b',
    (b i).image m.1,(u i).image m.2,fun n => ?_⟩
  rw [e n,Set.image_image]
  rfl

theorem expanding_seen (h : Expands c X Y) :
    Seen X Y (fun _ : Unit => Set.range (pos c)) := by
  obtain ⟨a,b,o,_,g⟩ := h
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨φ,d,_,_,e⟩ := g t (le_of_lt (show 0<t from ht))
  have nz : factor a b t ≠ 0 := by
    have hne := pow_ne_zero 2 (dilationScale_pos (a*t)).ne'
    intro bad
    apply hne
    rw [←factor_size a b t,bad]
    simp
  refine ⟨(),false,factor a b t,o-factor a b t*o,nz,?_⟩
  have r (s) : position X Y t s =
      sim false (factor a b t) (o-factor a b t*o) (pos c (φ s)) := by
    rw [e,sim]
    simp only [mirror,Bool.false_eq_true,if_false]
    ring
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,Set.mem_range_self (φ s),(r s).symm⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := d.surjective s
    exact ⟨x,r x⟩

theorem seen_sequence {K : ι → Set ℂ} {t : ℕ → ℝ}
    (p : ∀ n, 0 < t n) (z : Tendsto t atTop (𝓝 0))
    (obs : ∀ n, ∃ i, Related (K i) (Set.range (position X Y (t n)))) :
    Seen X Y K :=
  (tendsto_nhdsWithin_iff.mpr ⟨z,Eventually.of_forall p⟩ :
    Tendsto t atTop (𝓝[>] 0)).frequently (Eventually.of_forall obs).frequently

/-- A single template and an arbitrary sequence of determinant signs
suffice to recover the differential equation and the unique signature. -/
theorem reflected_sequence {K : Set ℂ} (b : IsCompact K) (u : K.Nontrivial)
    (f : Flow c X Y) {t : ℕ → ℝ} (p : ∀ n, 0 < t n)
    (z : Tendsto t atTop (𝓝 0))
    (obs : ∀ n, Related K (Set.range (position X Y (t n)))) :
    Solves c ∧ SelfSimilar c ∧ ∃! q : Signature, Canonical q ∧ Describes q c := by
  have e := seen_early (K:=fun _ : Unit => K) (fun _ => b) (fun _ => u)
    (seen_sequence p z fun n => ⟨(),obs n⟩)
  have h := f.fits e
  have s := solves_self h
  exact ⟨h,s,(all_shapes c).mp s⟩

def FiniteSnapshots (c : ClosedUnitFrenetCurve) :=
  ∃ (X Y : Position) (ι : Type) (_ : Finite ι) (K : ι → Set ℂ),
    Flow c X Y ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, (K i).Nontrivial) ∧ Seen X Y K

/-- The equivalence is for initial profiles, without assuming uniqueness
of arbitrary flows with that profile. -/
theorem finite_snapshots (c : ClosedUnitFrenetCurve) :
    FiniteSnapshots c ↔ SelfSimilar c := by
  constructor
  · rintro ⟨X,Y,ι,d,K,f,b,u,h⟩
    exact solves_self (f.fits (seen_early b u h))
  · rintro ⟨X,Y,f,h⟩
    exact ⟨X,Y,Unit,inferInstance,fun _ => Set.range (pos c),f,
      fun _ => compact_image c,fun _ => Images.nontrivial c,expanding_seen h⟩

theorem snapshots_classified (c : ClosedUnitFrenetCurve) :
    FiniteSnapshots c ↔ ∃! q : Signature, Canonical q ∧ Describes q c :=
  (finite_snapshots c).trans (all_shapes c)

end ClosedSimilarity.Extensions

#print axioms ClosedSimilarity.Extensions.seen_early
#print axioms ClosedSimilarity.Extensions.expanding_seen
#print axioms ClosedSimilarity.Extensions.seen_sequence
#print axioms ClosedSimilarity.Extensions.reflected_sequence
#print axioms ClosedSimilarity.Extensions.finite_snapshots
#print axioms ClosedSimilarity.Extensions.snapshots_classified
