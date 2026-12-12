import SolitonClassification.DiameterReturn

noncomputable section
open Real Set

namespace ClosedSimilarity.SlowStress

/-- Cosine interpolation on the shorter arc. If the midpoint value is small
in modulus, the endpoint values cannot both be large with the same sign. -/
private theorem cos_between {x y t : ℝ} (xt : x < t) (ty : t < y) (dist : y - x ≤ π)
    (ht : |cos t| < 1/2) :
    ¬ (1/2 < cos x ∧ 1/2 < cos y) ∧ ¬ (cos x < -(1/2) ∧ cos y < -(1/2)) := by
  have h₁ := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ty) (by linarith : y - t < π)
  have h₂ := sin_pos_of_pos_of_lt_pi (sub_pos.mpr xt) (by linarith : t - x < π)
  have h₃ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (xt.trans ty).le) dist
  have h₄ : sin (y-x) ≤ sin (y-t) + sin (t-x) := by
    calc
      _ = sin ((y-t)+(t-x)) := by ring_nf
      _ ≤ _ := by
        rw [sin_add]
        linarith only [mul_le_mul_of_nonneg_left (cos_le_one (t-x)) h₁.le,
          mul_le_mul_of_nonneg_right (cos_le_one (y-t)) h₂.le]
  have iden : sin (y-x) * cos t = sin (y-t) * cos x + sin (t-x) * cos y := by
    rw [sin_sub, sin_sub, sin_sub]
    ring
  obtain ⟨tl,tu⟩ := abs_lt.mp ht
  constructor
  · rintro ⟨hx,hy⟩
    linarith only [h₄, iden, mul_le_mul_of_nonneg_left tu.le h₃,
      mul_lt_mul_of_pos_left hx h₁, mul_lt_mul_of_pos_left hy h₂]
  · rintro ⟨hx,hy⟩
    linarith only [h₄, iden, mul_le_mul_of_nonneg_left tl.le h₃,
      mul_lt_mul_of_pos_left hx h₁, mul_lt_mul_of_pos_left hy h₂]

variable {f g h : ℝ → ℝ}

private theorem between_equal_values (df : ∀ x, HasDerivAt f (g x) x)
    {x y : ℝ} (xy : x < y) (eq : f x = f y) : ∃ t ∈ Ioo x y, g t = 0 :=
  exists_hasDerivAt_eq_zero xy (continuous_iff_continuousAt.mpr
    fun t => (df t).continuousAt).continuousOn eq (fun t _ => df t)

/-- There cannot be three stationary points in one turn. The estimates allow
an arbitrary phase, with no assumptions on the constant Fourier coefficient. -/
theorem two_extrema_critical (per : Function.Periodic f (2*π))
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    {φ : ℝ} (hg : ∀ x, |g x + sin (x+φ)| < 1/2) (hh : ∀ x, |h x + cos (x+φ)| < 1/2)
    {u v w : ℝ} (uv : u < v) (vw : v < w) (wu : w < u + 2*π)
    (gu : g u = 0) (gv : g v = 0) (gw : g w = 0) : False := by
  have per' (x : ℝ) : g (x+2*π) = g x := by
    have he : (fun t => f (t + 2*π)) = f := funext per
    have d := (df (x+2*π)).comp x ((hasDerivAt_id' x).add_const (2*π))
    change HasDerivAt (fun t => f (t + 2*π)) (g (x+2*π)*1) x at d
    rw [he, mul_one] at d
    exact d.unique (df x)
  have side {x : ℝ} (gx : g x = 0) : 1/2 < cos (x+φ) ∨ cos (x+φ) < -(1/2) := by
    have sx := hg x
    rw [gx, zero_add] at sx
    obtain ⟨sl,su⟩ := abs_lt.mp sx
    by_contra! hc
    nlinarith only [sin_sq_add_cos_sq (x+φ),
      mul_pos (sub_pos.mpr sl) (sub_pos.mpr su),
      mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hc.1)]
  have short {x y : ℝ} (xy : x < y) (dist : y - x ≤ π) (gx : g x = 0) (gy : g y = 0) :
      ¬ (1/2 < cos (x+φ) ∧ 1/2 < cos (y+φ)) ∧
        ¬ (cos (x+φ) < -(1/2) ∧ cos (y+φ) < -(1/2)) := by
    obtain ⟨t,⟨xt,ty⟩,ht⟩ := between_equal_values dg xy (gx.trans gy.symm)
    have ct := hh t
    rw [ht, zero_add] at ct
    exact cos_between (add_lt_add_left xt φ) (add_lt_add_left ty φ) (by linarith) ct
  have opposite {x y : ℝ} (xy : x < y) (yx : y < x + 2*π) (gx : g x = 0) (gy : g y = 0) :
      ¬ (1/2 < cos (x+φ) ∧ 1/2 < cos (y+φ)) ∧
        ¬ (cos (x+φ) < -(1/2) ∧ cos (y+φ) < -(1/2)) := by
    by_cases hxy : y - x ≤ π
    · exact short xy hxy gx gy
    have q := short yx (by linarith) gy ((per' x).trans gx)
    rw [add_right_comm x (2*π) φ, cos_add_two_pi] at q
    exact ⟨fun h => q.1 h.symm, fun h => q.2 h.symm⟩
  have a := opposite uv (vw.trans wu) gu gv
  have b := opposite vw (by linarith) gv gw
  have c := opposite (uv.trans vw) wu gu gw
  rcases side gu with hu|hu <;> rcases side gv with hv|hv <;> rcases side gw with hw|hw
  all_goals
    first
    | exact a.1 ⟨hu,hv⟩
    | exact a.2 ⟨hu,hv⟩
    | exact b.1 ⟨hv,hw⟩
    | exact b.2 ⟨hv,hw⟩
    | exact c.1 ⟨hu,hw⟩
    | exact c.2 ⟨hu,hw⟩

/-- Three distinct points of a level set cannot occur in cyclic order within
a single period. The third application of Rolle uses the periodic endpoint. -/
theorem two_extrema_ordered (per : Function.Periodic f (2*π))
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    {φ : ℝ} (hg : ∀ x, |g x + sin (x+φ)| < 1/2) (hh : ∀ x, |h x + cos (x+φ)| < 1/2)
    {x y z : ℝ} (xy : x < y) (yz : y < z) (zx : z < x + 2*π)
    (fx : f x = f y) (fy : f y = f z) : False := by
  obtain ⟨u,⟨xu,uy⟩,gu⟩ := between_equal_values df xy fx
  obtain ⟨v,⟨yv,vz⟩,gv⟩ := between_equal_values df yz fy
  obtain ⟨w,⟨zw,wx⟩,gw⟩ := between_equal_values df zx ((fx.trans fy).symm.trans (per x).symm)
  exact two_extrema_critical per df dg hg hh (uy.trans yv) (vz.trans zw) (by linarith) gu gv gw

/-- In every half-open period the zeros of a function with these derivative
bounds are covered by two points. More generally this holds at every level
c, so the conclusion is independent of the constant term. -/
theorem two_extrema (per : Function.Periodic f (2*π))
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    {φ : ℝ} (hg : ∀ x, |g x + sin (x+φ)| < 1/2) (hh : ∀ x, |h x + cos (x+φ)| < 1/2)
    (a c : ℝ) : ∃ x y : ℝ, ∀ z ∈ Ico a (a+2*π), f z = c → z = x ∨ z = y := by
  have bad {x y z : ℝ} (hx : x ∈ Ico a (a+2*π)) (hz : z ∈ Ico a (a+2*π))
      (fx : f x = c) (fy : f y = c) (fz : f z = c) (xy : x < y) (yz : y < z) : False :=
    two_extrema_ordered per df dg hg hh xy yz (by linarith only [hx.1, hz.2])
      (fx.trans fy.symm) (fy.trans fz.symm)
  by_cases ex : ∃ x ∈ Ico a (a+2*π), f x = c
  · obtain ⟨x,hx,fx⟩ := ex
    by_cases ey : ∃ y ∈ Ico a (a+2*π), f y = c ∧ y ≠ x
    · obtain ⟨y,hy,fy,yx⟩ := ey
      refine ⟨x,y,?_⟩
      intro z hz fz
      by_contra! hne
      rcases lt_or_gt_of_ne yx with yx|xy
      · rcases lt_or_gt_of_ne hne.1 with zx|xz
        · rcases lt_or_gt_of_ne hne.2 with zy|yz
          · exact bad hz hx fz fy fx zy yx
          · exact bad hy hx fy fz fx yz zx
        · exact bad hy hz fy fx fz yx xz
      · rcases lt_or_gt_of_ne hne.2 with zy|yz
        · rcases lt_or_gt_of_ne hne.1 with zx|xz
          · exact bad hz hy fz fx fy zx xy
          · exact bad hx hy fx fz fy xz zy
        · exact bad hx hz fx fy fz xy yz
    · exact ⟨x,x,fun z hz fz => Or.inl (by_contra fun ne => ey ⟨z,hz,fz,ne⟩)⟩
  · exact ⟨a,a,fun z hz fz => (ex ⟨z,hz,fz⟩).elim⟩

end ClosedSimilarity.SlowStress

#print axioms ClosedSimilarity.SlowStress.two_extrema
