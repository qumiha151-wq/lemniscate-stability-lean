import Migration.BendingVariation

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.Flow.ClosureProjection

/-- The real and imaginary components of the mean tangent in the rotating frame. -/
def R (g T : ℂ) := (conj g*T).re
def S (g T : ℂ) := (conj g*T).im
def e (g T : ℂ) : ℝ := ‖T-g‖⁻¹
def c (g T : ℂ) := (1-R g T)*(e g T)^3
def d (g T : ℂ) := (1-R g T)*e g T
def eθ (g T : ℂ) := -S g T*(e g T)^3
def cθ (g T : ℂ) := S g T*(e g T)^3-3*(1-R g T)*S g T*(e g T)^5
def cθθ (g T : ℂ) := R g T*(e g T)^3-6*(S g T)^2*(e g T)^5
    -3*(1-R g T)*R g T*(e g T)^5+15*(1-R g T)*(S g T)^2*(e g T)^7

private theorem square_gap {x σ k m : ℝ} (hx : 0≤x) (hm : x≤m) (hk : |x-1|≤k*σ) :
    |x^2-1|≤(k*(m+1))*σ := by
  rw [show x^2-1=(x-1)*(x+1) by ring,abs_mul,abs_of_nonneg (by linarith : 0≤x+1)]
  calc |x-1| *(x+1) ≤ (k*σ)*(m+1) := by
         exact mul_le_mul hk (by linarith) (by linarith) ((abs_nonneg _).trans hk)
       _ = _ := by ring

private theorem scalar_bounds {σ E A r s : ℝ} (q0 : 0≤σ) (qs : σ≤1/100)
    (ep : 0≤E) (es : E≤100/99) (eg : |E-1|≤(100/99)*σ)
    (ap : 0≤A) (am : A≤101/100) (ag : |A-1|≤σ)
    (rc : |r|≤σ) (sc : |s|≤σ) :
    let b:=A*E^3
    let o:=A*E
    let et := -s*E^3
    let bt := s*E^3-3*A*s*E^5
    let btt := r*E^3-6*s^2*E^5-3*A*r*E^5+15*A*s^2*E^7
    |E^2*b-o|≤7*σ ∧ |3*E^2*bt+E*et*b|≤16*σ ∧
      |E^2*btt+E*et*bt+(b^3-o)/2|≤12*σ ∧ |-s*E|≤(102/100)*σ := by
  dsimp only
  let M : ℝ := 100/99
  change E≤M at es
  change |E-1|≤M*σ at eg
  have e2:=square_gap ep es eg
  have e4:=square_gap (sq_nonneg E) (pow_le_pow_left₀ ep es 2) e2
  have e8:=square_gap (by positivity : 0≤(E^2)^2) (pow_le_pow_left₀ (sq_nonneg E) (pow_le_pow_left₀ ep es 2) 2) e4
  simp only [←pow_mul,Nat.reduceMul] at e4 e8
  have a2:=square_gap ap am (show |A-1|≤1*σ by simpa using ag)
  have s2 : |s|^2≤σ*(1/100) := by
    rw [sq]
    exact mul_le_mul sc (sc.trans qs) (abs_nonneg _) q0
  have et : |-s*E^3|≤(104/100)*σ := by
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤E^3)]
    calc |s| *E^3 ≤ σ*M^3 := by gcongr
         _ ≤ _ := by rw [mul_comm σ]; gcongr; norm_num [M]
  have bt : |s*E^3-3*A*s*E^5|≤(425/100)*σ := by
    apply (abs_sub _ _).trans
    norm_num only [abs_mul,abs_pow,abs_of_nonneg ap,abs_of_nonneg ep]
    calc |s| *E^3+3*A*|s| *E^5 ≤ σ*M^3+3*(101/100)*σ*M^5 := by gcongr
         _ ≤ _ := by norm_num [M]; linarith
  have btt : |r*E^3-6*s^2*E^5-3*A*r*E^5+15*A*s^2*E^7|≤(45/10)*σ := by
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    apply (add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans
    norm_num only [abs_mul,abs_pow,abs_of_nonneg ap,abs_of_nonneg ep]
    calc _ ≤ σ*M^3+6*(σ*(1/100))*M^5+3*(101/100)*σ*M^5+15*(101/100)*(σ*(1/100))*M^7 := by gcongr
         _ ≤ _ := by norm_num [M]; linarith
  have gap : |(A*E^3)^3-A*E|≤11*σ := by
    rw [show (A*E^3)^3-A*E=A*E*((A^2-1)*E^8+(E^8-1)) by ring,abs_mul,
      abs_of_nonneg (mul_nonneg ap ep)]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg ap ep)).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤E^8)]
    calc A*E*(|A^2-1| *E^8+|E^8-1|) ≤ (101/100)*M*((1*(101/100+1)*σ)*M^8+
             (M*(M+1)*(M^2+1)*(M^4+1))*σ) := by gcongr
         _ ≤ _ := by
           ring_nf
           norm_num [M]
           linarith
  constructor
  · rw [show E^2*(A*E^3)-A*E=A*E*(E^4-1) by ring,abs_mul,abs_of_nonneg (mul_nonneg ap ep)]
    calc _ ≤ (101/100)*M*((M*(M+1)*(M^2+1))*σ) := by gcongr
         _ ≤ _ := by norm_num [M]; linarith
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul (3*E^2),abs_of_nonneg (by positivity : 0≤3*E^2),abs_mul _ (A*E^3),
      abs_mul E,abs_of_nonneg ep,abs_of_nonneg (by positivity : 0≤A*E^3)]
    calc _ ≤ 3*M^2*((425/100)*σ)+M*((104/100)*σ)*((101/100)*M^3) := by gcongr
         _ ≤ _ := by norm_num [M]; linarith
  constructor
  · apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul (E^2),abs_of_nonneg (sq_nonneg _),abs_mul (E*_),
      abs_mul E,abs_of_nonneg ep,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    calc _ ≤ M^2*((45/10)*σ)+M*((104/100)*(1/100))*((425/100)*σ)+(11*σ)/2 := by
           have ets : |-s*E^3|≤(104/100)*(1/100) := et.trans (by gcongr)
           gcongr
         _ ≤ _ := by norm_num [M]; linarith
  · rw [abs_mul,abs_neg,abs_of_nonneg ep]
    calc _ ≤ σ*M := by gcongr
         _ ≤ _ := by norm_num [M]; linarith

/-- The four closure coefficients from a unit reference tangent and its discarded
mean. There are no hypotheses about the curvature or the size of its derivatives. -/
theorem coefficient_bounds (g T : ℂ) (hT : ‖T‖=1) (hg : ‖g‖≤1/100) :
    |e g T^2*c g T-d g T|≤7*‖g‖ ∧
    |3*e g T^2*cθ g T+e g T*eθ g T*c g T|≤16*‖g‖ ∧
    |e g T^2*cθθ g T+e g T*eθ g T*cθ g T+(c g T^3-d g T)/2|≤12*‖g‖ ∧
    |-S g T*e g T|≤(102/100)*‖g‖ := by
  have r : |R g T|≤‖g‖ := by simpa [R,norm_mul,hT] using (Complex.abs_re_le_norm (conj g*T))
  have s : |S g T|≤‖g‖ := by simpa [S,norm_mul,hT] using (Complex.abs_im_le_norm (conj g*T))
  have close : |‖T-g‖-1|≤‖g‖ := by simpa [hT,sub_sub_cancel_left] using abs_norm_sub_norm_le (T-g) T
  have lo : 99/100≤‖T-g‖ := by linarith [(abs_le.mp close).1]
  have pos : 0<‖T-g‖ := by linarith
  have es : e g T≤100/99 := by unfold e; rw [inv_le_comm₀ pos (by norm_num)]; norm_num; linarith
  apply scalar_bounds (norm_nonneg g) hg (inv_nonneg.mpr pos.le) es
  · change |‖T-g‖⁻¹-1|≤(100/99)*‖g‖
    rw [show ‖T-g‖⁻¹-1=-(‖T-g‖-1)*‖T-g‖⁻¹ by field_simp; ring,
      abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr pos.le),mul_comm (100/99)]
    exact mul_le_mul close es (inv_nonneg.mpr pos.le) (norm_nonneg g)
  · linarith [(abs_le.mp r).2]
  · linarith [(abs_le.mp r).1]
  · simpa using r
  · exact r
  · exact s

end MigrationGeometry.Flow.ClosureProjection
#print axioms MigrationGeometry.Flow.ClosureProjection.coefficient_bounds
