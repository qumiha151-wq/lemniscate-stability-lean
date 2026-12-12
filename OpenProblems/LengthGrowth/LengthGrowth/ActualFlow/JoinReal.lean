import LengthGrowth.ActualFlow.JoinTraced

/-! Reality of the localized jets and the two pasted fields, including
the derivative in the moving coordinate. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge

set_option maxHeartbeats 800000
variable {L : ℝ → ℝ} {a w η : ℝ} {g j : Forcing} {q v : Time H}

private theorem load_smul (r : ℝ) (F : Forcing) :
    realLoad ((r : ℂ) • F) = (r : ℂ) • realLoad F := by
  change realLoad (algebraMap ℝ ℂ r • F) = algebraMap ℝ ℂ r • realLoad F
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul]

section General
variable {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {p : Time V}

theorem Localized.real (b : Localized L V) (h : Response A η g p q) (i : Fin 5) :
    realLoad (b.T i p) = b.T i p := by
  apply realLoad_eq
  filter_upwards [b.formula i p, ae_restrict_of_ae h.real] with t ht hr
  have he (j : Fin 5) : ∀ᵐ x ∂half, (((p t).val j x).re : ℂ) = (p t).val j x := by
    have hh := realH_ae ((p t).val j)
    rw [hr j] at hh
    exact hh.symm
  apply Lp.ext
  filter_upwards [realH_ae (b.T i p t), ht, ae_all_iff.mpr he] with x hx hk hj
  rw [hx, hk, cutJet_linear, Complex.re_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.ofReal_mul, hj j]

theorem slice_real (h : Response A η g p q) (i : Fin 5) : realLoad (slice V i p) = slice V i p := by
  apply realLoad_eq
  filter_upwards [slice_ae i p, ae_restrict_of_ae h.real] with t ht hr
  rw [ht, hr i]

theorem restrict_real (h : Response A η g p q) (hg : realLoad g = g)
    (ha : ∀ d : V, (∀ i, realH (d.val i) = d.val i) → realH (A d) = A d) :
    realLoad (restrictTime q) = restrictTime q := by
  have h₀ := realLoad_real g
  rw [hg] at h₀
  apply realLoad_eq
  filter_upwards [restrictTime_ae q, ae_restrict_of_ae h.rhs, ae_restrict_of_ae h.real,
    half_pos, h₀] with t ht he hr hp hreal
  rw [ht, he, Edge.data, indicator_of_mem (mem_Ioi.mpr hp), map_add, hreal, ha _ hr]

theorem localRate_real (d : Cuts L a w) (h : Response A η g p q) (hg : realLoad g = g)
    (ha : ∀ z : V, (∀ i, realH (z.val i) = z.val i) → realH (A z) = A z) :
    realLoad (localRate d p q) = localRate d p q := by
  rw [localRate, map_add, d.rateOp.real, d.win.real, slice_real h 0, restrict_real h hg ha]

end General

variable {A : D →L[ℂ] H} {p : Time D} {u : Time E}

theorem space_real (R : Reflect L) (b : Localized L domain) (c : Localized L evenDomain)
    (h : Response A η g p q) (k : Response evenA η j u v) (i : Fin 5) :
    realLoad (spaceField R b c p u i) = spaceField R b c p u i := by
  have hs : (-1:ℂ)^i.val = ((-1:ℝ)^i.val : ℝ) := by simp
  rw [spaceField, map_add, hs, load_smul, R.real, b.real h, c.real k]

theorem time_real (R : Reflect L) (d : Cuts L a w) (c : Localized L evenDomain)
    (h : Response A η g p q) (k : Response evenA η j u v)
    (hg : realLoad g = g) (hj : realLoad j = j) (ha : PreservesReal A) :
    realLoad (timeField R d c p q u v) = timeField R d c p q u v := by
  have hl (z : D) (hz : ∀ i, realH (z.val i) = z.val i) : realH (A z) = A z :=
    (ha z).trans (congrArg A (Subtype.ext (funext hz)))
  have hr (z : E) (hz : ∀ i, realH (z.val i) = z.val i) : realH (evenA z) = evenA z :=
    (even_real z).trans (congrArg evenA (Subtype.ext (funext hz)))
  rw [timeField, map_add, R.real, map_add, load_smul, c.real k, localRate_real d h hg hl,
    localRate_real d k hj hr]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.space_real
#print axioms LengthGrowth.RotatingFront.Rows.Join.time_real

