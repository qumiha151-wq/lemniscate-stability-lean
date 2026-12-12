import LengthGrowth.ActualFlow.StripLower

/-! The derivative witnesses in a strip agree with the canonical
iterated derivatives on the closed interval, including the one-sided
derivatives at its two endpoints. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

def stripJet (f : ℝ → ℝ → ℝ) (m : ℕ) (t z : ℝ) : ℝ :=
  iteratedDerivWithin m (f t) (Icc (0:ℝ) 1) z

@[simp] theorem stripJet_zero (f : ℝ → ℝ → ℝ) : stripJet f 0 = f := by
  funext t z
  rw [stripJet,iteratedDerivWithin_zero]

variable {a T : ℝ} {m n : ℕ} {i j : Bool} {f g : ℝ → ℝ → ℝ} {t : ℝ}

theorem StripLink.jet_eq (h : StripLink a T (stripJet f m) g) :
    ∀ t ∈ Icc a T, ∀ z ∈ Icc (0:ℝ) 1, g t z = stripJet f (m+1) t z := by
  intro t ht z hz
  rw [stripJet,iteratedDerivWithin_succ]
  exact ((h t ht z hz).derivWithin (uniqueDiffOn_Icc_zero_one z hz)).symm

theorem Strip.jet (h : Strip a T n i j f) (hm : m ≤ n) :
    Strip a T (n-m) (if Even m then i else !i) (if Even m then j else !j) (stripJet f m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have h' := ih (by omega)
    rw [show n-m = n-(m+1)+1 by omega] at h'
    obtain ⟨g,hd,hg⟩ := h'.step
    have he := hg.congr hd.jet_eq
    by_cases hp : Even m <;> simpa [Nat.even_add_one,hp] using he

theorem Strip.has_jet (h : Strip a T n i j f) (hm : m < n) :
    StripLink a T (stripJet f m) (stripJet f (m+1)) := by
  have h' := h.jet hm.le
  rw [show n-m = n-(m+1)+1 by omega] at h'
  obtain ⟨g,hd,_⟩ := h'.step
  intro t ht z hz
  rw [← hd.jet_eq t ht z hz]
  exact hd t ht z hz

theorem Strip.contDiff (h : Strip a T n i j f) (ht : t ∈ Icc a T) :
    ContDiffOn ℝ n (f t) (Icc (0:ℝ) 1) := by
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv
    (n := (n : ℕ∞)) uniqueDiffOn_Icc_zero_one).mpr
  constructor
  · intro m hm
    exact (h.jet (show m ≤ n by exact_mod_cast hm)).base.slice ht
  · intro m hm z hz
    exact (h.has_jet (show m < n by exact_mod_cast hm) t ht z hz).differentiableWithinAt

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.jet
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.has_jet
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.contDiff

