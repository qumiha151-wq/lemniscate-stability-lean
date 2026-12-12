import LengthGrowth.ActualFlow.TailPolynomial

noncomputable section
namespace LengthGrowth.RotatingFront.Tail

abbrev V2 := Fin 2 → ℝ

def at2 (i : Fin 2) : V2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
def at4 (i : Fin 4) : V4 →L[ℝ] ℝ := ContinuousLinearMap.proj i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pair (x y : E →L[ℝ] ℝ) : E →L[ℝ] V2 :=
  ContinuousLinearMap.pi ![x,y]

def quad (x y z w : E →L[ℝ] ℝ) : E →L[ℝ] V4 :=
  ContinuousLinearMap.pi ![x,y,z,w]

@[simp] theorem pair_fst (x y : E →L[ℝ] ℝ) (u : E) : pair x y u 0 = x u := rfl
@[simp] theorem pair_snd (x y : E →L[ℝ] ℝ) (u : E) : pair x y u 1 = y u := rfl
@[simp] theorem quad_0 (x y z w : E →L[ℝ] ℝ) (u : E) : quad x y z w u 0 = x u := rfl
@[simp] theorem quad_1 (x y z w : E →L[ℝ] ℝ) (u : E) : quad x y z w u 1 = y u := rfl
@[simp] theorem quad_2 (x y z w : E →L[ℝ] ℝ) (u : E) : quad x y z w u 2 = z u := rfl
@[simp] theorem quad_3 (x y z w : E →L[ℝ] ℝ) (u : E) : quad x y z w u 3 = w u := rfl
@[simp] theorem at2_app (i : Fin 2) (x : V2) : at2 i x = x i := rfl
@[simp] theorem at4_app (i : Fin 4) (x : V4) : at4 i x = x i := rfl

theorem eq2 {x y : V2} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact a
  · exact b

theorem eq4 {x y : V4} (a : x 0 = y 0) (b : x 1 = y 1)
    (c : x 2 = y 2) (d : x 3 = y 3) : x = y := by
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem le2 {x : V2} {M : ℝ} (a : |x 0| ≤ M) (b : |x 1| ≤ M) :
    ‖x‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans a)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact a
  · exact b

theorem le4 {x : V4} {M : ℝ} (a : |x 0| ≤ M) (b : |x 1| ≤ M)
    (c : |x 2| ≤ M) (d : |x 3| ≤ M) : ‖x‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans a)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem coord2 (x : V2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

def linear (w : ℝ) : V4 →L[ℝ] V4 :=
  quad (at4 1) (((-3/2:ℝ) • at4 0)+at4 2) (-w • at4 0+at4 3)
    (((-1/2:ℝ) • at4 0)-at4 2)

def top : V4 →L[ℝ] V2 := pair (at4 0) (at4 1)
def bottom : V4 →L[ℝ] V2 := pair (at4 2) (at4 3)

def sheet (w a v : ℝ) : V2 →L[ℝ] V2 :=
  pair ((3/2-v) • at2 0 - (2*a) • at2 1)
    ((w+2*a*v) • at2 0 + (3/2-v+4*a^2) • at2 1)

def includePlane (w a v : ℝ) : V2 →L[ℝ] V4 :=
  quad (at2 0) (at2 1) ((at2 0).comp (sheet w a v)) ((at2 1).comp (sheet w a v))

def boundary (w a v : ℝ) : V4 →L[ℝ] V2 :=
  pair (at4 2 - (3/2-v) • at4 0 + (2*a) • at4 1)
    (at4 3 - (w+2*a*v) • at4 0 - (3/2-v+4*a^2) • at4 1)

def J (a v : ℝ) : V2 →L[ℝ] V2 :=
  pair (a • at2 0 + at2 1) (-v • at2 0 - a • at2 1)

theorem top_incl (w a v : ℝ) (x : V2) :
    top (includePlane w a v x) = x := by apply eq2 <;> rfl

theorem boundary_sub (w a v : ℝ) (x : V4) :
    boundary w a v x = bottom x - sheet w a v (top x) := by
  apply eq2 <;> simp [boundary,sheet,top,bottom] <;> ring

theorem boundary_zero (w a v : ℝ) (x : V2) :
    boundary w a v (includePlane w a v x) = 0 := by
  apply eq2 <;> simp [boundary,includePlane,sheet]

theorem split_eq {w a v : ℝ} {x : V4} (h : boundary w a v x = 0) :
    includePlane w a v (top x) = x := by
  rw [boundary_sub,sub_eq_zero] at h
  apply eq4
  · rfl
  · rfl
  · exact congrFun h.symm 0
  · exact congrFun h.symm 1

theorem J_sq (a v : ℝ) (x : V2) : J a v (J a v x) = (a^2-v) • x := by
  apply eq2 <;> simp [J] <;> ring

theorem intertwine (w a v r : ℝ) (hs : v+r=5/2+4*a^2) (hp : v*r=2)
    (hw : 2*a*(r-v)=w) (x : V2) :
    linear w (includePlane w a v x) =
      includePlane w a v (J a v x - a • x) := by
  apply eq4 <;> simp [linear,includePlane,sheet,J]
  · ring
  · ring
  · linear_combination (-v*x 0-2*a*x 1)*hs + x 0*hp + x 1*hw

theorem top_bound (x : V4) : ‖top x‖ ≤ ‖x‖ := le2 (coord4 x 0) (coord4 x 1)
theorem bot_bound (x : V4) : ‖bottom x‖ ≤ ‖x‖ := le2 (coord4 x 2) (coord4 x 3)

theorem row_bound {a b x y p q N : ℝ} (ha : |a| ≤ p) (hb : |b| ≤ q)
    (hx : |x| ≤ N) (hy : |y| ≤ N) : |a*x+b*y| ≤ (p+q)*N := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha))
      (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb))

theorem J_bound {a v : ℝ} (ha : |a| ≤ 1/3) (hv : |v| ≤ 8/5) (x : V2) :
    ‖J a v x‖ ≤ 3*‖x‖ := by
  apply le2 <;> simp only [J,pair_fst,pair_snd,add_apply,sub_apply,smul_apply,at2_app,smul_eq_mul]
  · have u := row_bound ha (show |(1:ℝ)| ≤ 1 by norm_num) (coord2 x 0) (coord2 x 1)
    rw [one_mul] at u
    linarith [norm_nonneg x]
  · rw [sub_eq_add_neg,← neg_mul]
    exact (row_bound (by simpa using hv : |-v| ≤ 8/5) (by simpa using ha : |-a| ≤ 1/3)
        (coord2 x 0) (coord2 x 1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem sheet_bound {w a v : ℝ} (hw : |w| ≤ 12/100) (ha : |a| ≤ 1/3)
    (hv : 1 ≤ v) (hv' : v ≤ 8/5) (x : V2) : ‖sheet w a v x‖ ≤ 3*‖x‖ := by
  have h1 : |3/2-v| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |2*a| ≤ 2/3 := by rw [abs_mul]; norm_num; linarith
  have h3 : |w+2*a*v| ≤ 3/2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (show 0 < v by linarith)]
    have h := mul_le_mul h2 hv' (by linarith) (by norm_num)
    linarith
  have h4 : |3/2-v+4*a^2| ≤ 1 := by
    have ha2 : a^2 ≤ 1/9 := by
      nlinarith only [abs_le.mp ha, sq_abs a, abs_nonneg a, ha]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (show 0 ≤ 4*a^2 by positivity)]
      linarith)
  apply le2 <;> simp only [sheet,pair_fst,pair_snd,add_apply,sub_apply,smul_apply,at2_app,smul_eq_mul]
  · rw [sub_eq_add_neg,← neg_mul]
    exact (row_bound h1 (by simpa using h2 : |-(2*a)| ≤ 2/3)
      (coord2 x 0) (coord2 x 1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  · exact (row_bound h3 h4 (coord2 x 0) (coord2 x 1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem boundary_bound {w a v : ℝ} (hw : |w| ≤ 12/100) (ha : |a| ≤ 1/3)
    (hv : 1 ≤ v) (hv' : v ≤ 8/5) : ‖boundary w a v‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [boundary_sub]
  apply (norm_sub_le _ _).trans
  linarith only [bot_bound x,sheet_bound hw ha hv hv' (top x),top_bound x]

theorem incl_bound {w a v : ℝ} (hw : |w| ≤ 12/100) (ha : |a| ≤ 1/3)
    (hv : 1 ≤ v) (hv' : v ≤ 8/5) (x : V2) :
    ‖includePlane w a v x‖ ≤ 3*‖x‖ := by
  have h := sheet_bound hw ha hv hv' x
  apply le4
  · exact (coord2 x 0).trans (by linarith [norm_nonneg x])
  · exact (coord2 x 1).trans (by linarith [norm_nonneg x])
  · exact (coord2 _ 0).trans h
  · exact (coord2 _ 1).trans h

end LengthGrowth.RotatingFront.Tail
