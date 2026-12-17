import SolitonClassification.ArcCount
import SolitonClassification.Contact.Polynomials

/-! Rolle descent with variable speed and a uniform interval for zero counting. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Observation

variable {a b : ℝ} {n : ℕ} {u v r : ℝ → ℝ}

def Zeros (u : ℝ → ℝ) (a b : ℝ) (n : ℕ) :=
  ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i, x i ∈ Icc a b ∧ u (x i)=0

theorem choose_points {S : Set ℝ} (h : (↑n : ℕ∞)≤S.encard) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i, x i ∈ S := by
  obtain ⟨T,d,e⟩ := exists_subset_encard_eq h
  have f := finite_of_encard_eq_coe e
  rw [f.encard_eq_coe_toFinset_card] at e
  have z : f.toFinset.card=n := by exact_mod_cast e
  exact ⟨f.toFinset.orderEmbOfFin z,(f.toFinset.orderEmbOfFin z).strictMono,
    fun i => d (f.mem_toFinset.mp (f.toFinset.orderEmbOfFin_mem z i))⟩

theorem Zeros.descend (w : Zeros u a b (n+1))
    (d : ∀ t∈Icc a b, HasDerivAt u (r t*v t) t)
    (e : ∀ t∈Icc a b, r t≠0) : Zeros v a b n := by
  obtain ⟨x,j,h⟩ := w
  have step (i : Fin n) : ∃ y, x i.castSucc < y ∧ y < x i.succ ∧ y∈Icc a b ∧ v y=0 := by
    have m : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (h i.castSucc).1.1 (h i.succ).1.2
    obtain ⟨y,p,g⟩ := exists_hasDerivAt_eq_zero (j (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
      (show ContinuousOn u (Icc (x i.castSucc) (x i.succ)) from
        fun t ht => (d t (m ht)).continuousAt.continuousWithinAt)
      ((h i.castSucc).2.trans (h i.succ).2.symm)
      (fun t ht => d t (m (Ioo_subset_Icc_self ht)))
    have q := m (Ioo_subset_Icc_self p)
    exact ⟨y,p.1,p.2,q,(mul_eq_zero.mp g).resolve_left (e y q)⟩
  choose y p q h' z using step
  refine ⟨y,?_,fun i => ⟨h' i,z i⟩⟩
  intro i k ik
  have a : i.succ ≤ k.castSucc := by change i.val+1 ≤ k.val; exact ik
  exact (q i).trans_le ((j.monotone a).trans (p k).le)

theorem all_roots {u : ℕ → ℝ → ℝ}
    (d : ∀ i t, t∈Icc a b → HasDerivAt (u i) (r t*u (i+1) t) t)
    (e : ∀ t∈Icc a b, r t≠0) (z : Zeros (u 0) a b n) :
    ∀ i<n, ∃ x∈Icc a b, u i x=0 := by
  induction n generalizing u with
  | zero => intro i h;omega
  | succ n ih =>
    intro i h
    cases i with
    | zero =>
      obtain ⟨x,_,j⟩ := z
      exact ⟨x 0,j 0⟩
    | succ i =>
      exact ih (u:=fun k => u (k+1)) (fun k => d (k+1)) (z.descend (d 0) e) i (by omega)

end Observation

end

section

namespace Observation
open Shooting

variable {a b B K : ℝ} {n : ℕ} {u : ℕ → ℝ → ℝ} {r : ℝ → ℝ}

theorem peak (d : ∀ i t, t∈Icc a b → HasDerivAt (u i) (r t*u (i+1) t) t)
    (k : 0<n) (w : a≤b) :
    ∃ i<n, ∃ y∈Icc a b, ∀ j<n, ∀ x∈Icc a b, |u j x|≤|u i y| := by
  have h (i : ℕ) : ContinuousOn (fun t => |u i t|) (Icc a b) :=
    (show ContinuousOn (u i) (Icc a b) from
      fun t ht => (d i t ht).continuousAt.continuousWithinAt).abs
  choose y e v using (fun i => isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr w) (h i))
  obtain ⟨i,l,m⟩ := Finset.exists_max_image (Finset.range n) (fun i => |u i (y i)|)
    ⟨0,Finset.mem_range.mpr k⟩
  exact ⟨i,Finset.mem_range.mp l,y i,e i,
    fun j hj _ hx => (v j hx).trans (m j (Finset.mem_range.mpr hj))⟩

theorem at_roots (d : ∀ i t, t∈Icc a b → HasDerivAt (u i) (r t*u (i+1) t) t)
    (k : 0<n) (g : 1≤B) (v : ∀ t∈Icc a b, |r t|≤K)
    (h : ∀ t∈Icc a b, ∀ A : ℝ, 0≤A → (∀ i<n, |u i t|≤A) → |u n t|≤B*A)
    (small : K*B*(b-a)<1) (z : ∀ i<n, ∃ t∈Icc a b, u i t=0) :
    ∀ j<n, ∀ t∈Icc a b, u j t=0 := by
  obtain ⟨o,ho,_⟩ := z 0 k
  obtain ⟨i,l,y,e,m⟩ := peak d k (ho.1.trans ho.2)
  obtain ⟨x,p,r₀⟩ := z i l
  let S := |u i y|
  have f := (abs_nonneg _).trans (v x p)
  have r₁ : 0≤S := abs_nonneg _
  have r₂ : 0<B := zero_lt_one.trans_le g
  have bnd (t) (ht : t∈Icc a b) : |r t*u (i+1) t|≤K*(B*S) := by
    rw [abs_mul]
    apply mul_le_mul (v t ht) _ (abs_nonneg _) f
    rcases (Nat.succ_le_of_lt l).eq_or_lt with t₁|t₁
    · rw [show i+1=n from t₁]
      exact h t ht S r₁ (fun j hj => m j hj t ht)
    · exact (m _ t₁ t ht).trans (le_mul_of_one_le_left r₁ g)
  have est := control (s:=x) (t:=y) (fun s h' => d i s (uIcc_subset_Icc p e h'))
    (fun s h' => bnd s (uIcc_subset_Icc p e h'))
  rw [r₀,sub_zero] at est
  have dist : |y-x|≤b-a := abs_le.mpr ⟨by linarith [p.2,e.1],by linarith [p.1,e.2]⟩
  have j : S≤K*B*(b-a)*S := by
    calc
      _ ≤ K*(B*S)*(b-a) := est.trans (mul_le_mul_of_nonneg_left dist (by positivity))
      _ = _ := by ring
  have t : S≤0 := by nlinarith only [small,j,r₁]
  exact fun j hj _ hx => abs_nonpos_iff.mp ((m j hj _ hx).trans t)

end Observation

end

section

namespace Observation
open MvPolynomial
variable {ι : Type} [Fintype ι]

def Rule (V : ι → Pol ι) (p : Pol ι) (R δ : ℝ) (n : ℕ) : Prop :=
    ∀ {a b K : ℝ} {z : ℝ → ι → ℝ} {r : ℝ → ℝ},
      K*(b-a)≤δ →
      (∀ t∈Icc a b, Moving V z t (r t)) →
      (∀ t∈Icc a b, r t≠0) →
      (∀ t∈Icc a b, |r t|≤K) →
      (∀ t∈Icc a b, ∀ i, |z t i|≤R) →
      Zeros (fun t => eval (z t) p) a b n →
      ∀ t∈Icc a b, eval (z t) p=0

/-- The length and number of zeros are independent of initial data, of the
specific path and of the clock.  The clock may have either orientation. -/
theorem window (V : ι → Pol ι) (p : Pol ι) (R : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ ∃ n : ℕ, 0<n ∧ Rule V p R δ n := by
  obtain ⟨n,d,B,e,q⟩ := finite_law (readings V p) R
  have b₀ := zero_lt_one.trans_le e
  refine ⟨1/(2*B),by positivity,n,d,?_⟩
  intro a b K z r size moving nonzero clock bounded roots
  let f (i : ℕ) (t : ℝ) := eval (z t) (readings V p i)
  have h (i t) (ht : t∈Icc a b) : HasDerivAt (f i) (r t*f (i+1) t) t :=
    reading_rate V p (moving t ht) i
  have w : Zeros (f 0) a b n := by simpa [f,readings] using roots
  have j := all_roots h nonzero w
  have s : K*B*(b-a)<1 := by
    rw [le_div_iff₀ (by positivity)] at size
    linarith only [size]
  simpa only [f,readings] using at_roots h d e clock (fun t ht A => q _ A (bounded t ht)) s j 0 d

end Observation

end

end ClosedSimilarity.ShapeMoments.Contact
