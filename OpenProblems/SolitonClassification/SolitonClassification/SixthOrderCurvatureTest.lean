import SolitonClassification.CurvatureRecognition

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open JetSampling ScalarReconstruction
set_option maxHeartbeats 1000000

/-- Only the triple inflection needs a row above order four. At that
inflection the rank test uses just the nonzero third derivative. -/
def shortRank (k : ℝ→ℝ) (s : ℝ) : Prop :=
  (∃ i≤4,∃ j≤4,rowMinor (firstColumn k) (deriv k) i j s≠0) ∨
  (k s=0 ∧ iteratedDeriv 1 k s=0 ∧ iteratedDeriv 2 k s=0 ∧ iteratedDeriv 3 k s≠0)

def sixthTest (k : ℝ→ℝ) : Prop :=
  (∀s,wronskian (firstColumn k) (deriv k) (curvatureLoad k) s=0) ∧
  (∀s,shortRank k s) ∧
  (∃s,minor (firstColumn k) (deriv k) s≠0 ∧ 0<fitA (firstColumn k) (deriv k) (curvatureLoad k) s)

private theorem minor_read {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) (s : ℝ)
    {i j : ℕ} (hi : i≤6) (hj : j≤6) :
    rowMinor (firstColumn k) (deriv k) i j s=
    squareRow (fun n=>iteratedDeriv n k s) i*iteratedDeriv (j+1) k s-
    squareRow (fun n=>iteratedDeriv n k s) j*iteratedDeriv (i+1) k s := by
  unfold rowMinor firstColumn
  rw [square_derivs hk s hi,square_derivs hk s hj,iteratedDeriv_succ',iteratedDeriv_succ']

private theorem short_implies_rank {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) {s : ℝ}
    (cond : shortRank k s) : ∃i≤6,∃j≤6,rowMinor (firstColumn k) (deriv k) i j s≠0 := by
  rcases cond with ⟨i,hi,j,hj,det⟩ | ⟨kz,vz,wz,jn⟩
  · exact ⟨i,by omega,j,by omega,det⟩
  · refine ⟨2,by decide,6,by decide,?_⟩
    rw [minor_read hk s (by decide) (by decide)]
    simp [squareRow,iteratedDeriv_zero,kz,vz,wz,jn]

private theorem physical_short {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (hk : ContDiff ℝ ∞ u.k) (pos : 0<a) (non : ∃s t,u.k s≠u.k t) (s : ℝ) :
    shortRank u.k s := by
  let z:=sample u s
  have md (i j) (hi:i≤4) (hj:j≤4) : rowMinor (firstColumn u.k) (deriv u.k) i j s=
      squareRow z i*z (j+1)-squareRow z j*z (i+1) := minor_read hk s (by omega) (by omega)
  obtain ⟨x,y,ne⟩:=non
  by_cases zero : z 0=0
  · by_cases simple : z 1=0
    · by_cases double : z 2=0
      · right
        exact ⟨zero,simple,double,fun hz=>by
          have line:=constant_of_four_zero_jets u pos s zero simple double hz
          exact ne ((line x).trans (line y).symm)⟩
      · left
        refine ⟨1,by decide,4,by decide,?_⟩
        rw [md 1 4 (by decide) (by decide)]
        simp [squareRow,zero,simple,double]
    · left
      refine ⟨0,by decide,2,by decide,?_⟩
      rw [md 0 2 (by decide) (by decide)]
      simp [squareRow,zero,simple]
  · left
    by_contra! none
    let c:=z 1/z 0^2
    have rows (i : ℕ) (hi : i≤4) : z (i+1)=c*squareRow z i := by
      have e:=none 0 (by decide) i hi
      rw [md 0 i (by decide) hi] at e
      change z 0^2*z (i+1)-squareRow z i*z 1=0 at e
      dsimp only [c]
      field_simp
      linarith only [e]
    have same:=riccati_rows_force_circle u pos s c zero rows
    exact ne ((same x).trans (same y).symm)

theorem sixth_test_iff {k : ℝ→ℝ} {L : ℝ} (hk : ContDiff ℝ ∞ k)
    (period : Function.Periodic k L) (non : ∃s t,k s≠k t) :
    sixthTest k ↔ ∃a>0,∃b : ℝ,∃u : PeriodicSupportProfile a b L,u.k=k := by
  constructor
  · rintro ⟨W,rank,anchor⟩
    exact (recognize_periodic_support hk period non).mp ⟨W,fun s=>short_implies_rank hk (rank s),anchor⟩
  · intro existsU
    have checked:=(recognize_periodic_support hk period non).mpr existsU
    obtain ⟨a,pos,b,u,rfl⟩:=existsU
    exact ⟨checked.1,physical_short u hk pos non,checked.2.2⟩

theorem closed_immersion_of_sixth_test {k : ℝ→ℝ} {L : ℝ} (hk : ContDiff ℝ ∞ k)
    (period : Function.Periodic k L) (non : ∃s t,k s≠k t) (hL : 0<L)
    (m : ℤ) (turn : (∫ s in 0..L,k s)=m*(2*Real.pi)) (test : sixthTest k) :
    ∃ a>0,∃ b : ℝ,∃ X Y : ℝ→ℝ, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧
      Function.Periodic X L ∧ Function.Periodic Y L ∧
      (∀s,deriv X s^2+deriv Y s^2=1) ∧
      (∀s,deriv X s*deriv (deriv Y) s-deriv Y s*deriv (deriv X) s=k s) ∧
      (∀s,deriv (deriv k) s+k s^3/2= -a*(X s*(-deriv Y s)+Y s*deriv X s)-
          b*(X s*deriv X s+Y s*deriv Y s)) := by
  obtain ⟨a,ap,b,u,rfl⟩:=(sixth_test_iff hk period non).mp test
  have someNon : ∃s,u.k s≠0 := by
    by_contra! all
    obtain ⟨x,y,ne⟩:=non
    exact ne ((all x).trans (all y).symm)
  obtain ⟨X,Y,_,h⟩:=exists_closed_soliton_of_scalar_equation hk (scalarEquation_of_periodicSupportProfile u)
    hL period someNon (by positivity) m turn
  exact ⟨a,ap,b,X,Y,h⟩

#print axioms sixth_test_iff
#print axioms closed_immersion_of_sixth_test
end ClosedSimilarity.IntrinsicRecognition
