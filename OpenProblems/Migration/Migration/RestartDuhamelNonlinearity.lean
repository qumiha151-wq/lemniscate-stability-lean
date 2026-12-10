import Migration.RestartDuhamelProduct

noncomputable section
namespace MigrationGeometry.RestartDuhamel
variable {h : ℝ}
set_option maxHeartbeats 800000

def multiplier (w : ℤ→ℂ) (hw : ∀n, ‖w n‖≤1) (a : Spectrum h) : Spectrum h := by
  refine ⟨fun n=>w n • a n, (lp.memℓp a).mono' ?_⟩
  intro n
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw n)

theorem multiplier_bound (w : ℤ→ℂ) (hw : ∀n, ‖w n‖≤1) (a : Spectrum h) :
    ‖multiplier w hw a‖≤‖a‖ := by
  apply lp.norm_mono (by norm_num : (1:ENNReal)≠0)
  intro n; change ‖w n • a n‖≤‖a n‖
  rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw n)

theorem multiplier_change (w : ℤ→ℂ) (hw : ∀n, ‖w n‖≤1) (a b : Spectrum h) :
    ‖multiplier w hw a-multiplier w hw b‖≤‖a-b‖ := by
  have e : multiplier w hw a-multiplier w hw b=multiplier w hw (a-b) := by
    apply Subtype.ext; funext n
    exact (smul_sub (w n) (a n) (b n)).symm
  rw [e]; exact multiplier_bound .. 

def firstSymbol (n : ℤ) : ℂ := Complex.I*((n:ℝ)/(1+(n:ℝ)^2):ℝ)
def secondSymbol (n : ℤ) : ℂ := (-((n:ℝ)^2)/(1+(n:ℝ)^2):ℝ)
def primitiveSymbol (n : ℤ) : ℂ := -Complex.I*((n:ℝ)⁻¹:ℝ)

theorem firstSmall (n : ℤ) : ‖firstSymbol n‖≤1 := by
  have h : 0<1+(n:ℝ)^2 := by positivity
  simp only [firstSymbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos h]
  apply (div_le_iff₀ h).2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((n:ℝ)-1),sq_nonneg ((n:ℝ)+1),sq_nonneg (n:ℝ)]

theorem secondSmall (n : ℤ) : ‖secondSymbol n‖≤1 := by
  have h : 0<1+(n:ℝ)^2 := by positivity
  simp only [secondSymbol,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_pos h,abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply (div_le_iff₀ h).2;linarith

theorem primitiveSmall (n : ℤ) : ‖primitiveSymbol n‖≤1 := by
  simp only [primitiveSymbol,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_inv]
  by_cases hn : n=0
  · simp [hn]
  · have ha : (1:ℤ)≤|n| := by have hp:=abs_pos.mpr hn;omega
    have hb : (1:ℝ)≤|(n:ℝ)| := by exact_mod_cast ha
    simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hb)

def angleRhs (a : Spectrum h) : Spectrum h :=
  let v:=multiplier firstSymbol firstSmall a
  let w:=multiplier secondSymbol secondSmall a
  let v₂:=product v v
  let stress:=product w w+(-1/2:ℝ) • product v₂ v₂
  (-(5/2):ℝ) • product v₂ w + product v (multiplier primitiveSymbol primitiveSmall stress)

/-- Size and Lipschitz bounds in the closed ball of radius R, for the
intermediate expressions in the angle equation. -/
private structure Bounds (R : ℝ) (N : Spectrum h→Spectrum h) (M C : ℝ) : Prop where
  size : ∀x, ‖x‖≤R → ‖N x‖≤M
  change : ∀x y, ‖x‖≤R → ‖y‖≤R → ‖N x-N y‖≤C*‖x-y‖

private theorem Bounds.prod {R M K A B : ℝ} {N P : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (q : Bounds R P K B) (hm : 0≤M) (_hk : 0≤K) :
    Bounds R (fun x=>product (N x) (P x)) (M*K) (M*B+A*K) := by
  constructor
  · intro x hx;exact (product_norm ..).trans (mul_le_mul (p.size x hx) (q.size x hx) (norm_nonneg _) hm)
  · intro x y hx hy
    apply (product_change ..).trans
    calc
      _ ≤ M*(B*‖x-y‖)+(A*‖x-y‖)*K := add_le_add
        (mul_le_mul (p.size x hx) (q.change x y hx hy) (norm_nonneg _) hm)
        (mul_le_mul (p.change x y hx hy) (q.size y hy) (norm_nonneg _)
          ((norm_nonneg _).trans (p.change x y hx hy)))
      _ = _ := by ring

private theorem Bounds.plus {R M K A B : ℝ} {N P : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (q : Bounds R P K B) :
    Bounds R (fun x=>N x+P x) (M+K) (A+B) := by
  constructor
  · intro x hx;exact (norm_add_le ..).trans (add_le_add (p.size x hx) (q.size x hx))
  · intro x y hx hy;rw [show N x+P x-(N y+P y)=(N x-N y)+(P x-P y) by abel,add_mul]
    exact (norm_add_le ..).trans (add_le_add (p.change x y hx hy) (q.change x y hx hy))

private theorem Bounds.scale {R M A : ℝ} {N : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (c : ℝ) : Bounds R (fun x=>c • N x) (|c| * M) (|c| * A) := by
  constructor
  · intro x hx;rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (p.size x hx) (abs_nonneg _)
  · intro x y hx hy;rw [←smul_sub c (N x) (N y),norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p.change x y hx hy) (abs_nonneg _)

private theorem Bounds.mult {R M A : ℝ} {N : Spectrum h→Spectrum h}
    (p : Bounds R N M A) (w : ℤ→ℂ) (hw : ∀n,‖w n‖≤1) :
    Bounds R (fun x=>multiplier w hw (N x)) M A :=
  ⟨fun x hx=>(multiplier_bound ..).trans (p.size x hx),
   fun x y hx hy=>(multiplier_change ..).trans (p.change x y hx hy)⟩

theorem rhs_bounds {R : ℝ} (hr : 0≤R) :
    (∀x:Spectrum h, ‖x‖≤R → ‖angleRhs x‖≤(7*R^3+R^5)/2) ∧
    (∀x y:Spectrum h, ‖x‖≤R → ‖y‖≤R → ‖angleRhs x-angleRhs y‖≤((21*R^2+5*R^4)/2)*‖x-y‖) := by
  have ident : Bounds R (id : Spectrum h→Spectrum h) R 1 :=
    ⟨fun _ hx=>hx,fun _ _ _ _=>by simp⟩
  have v:=ident.mult firstSymbol firstSmall
  have w:=ident.mult secondSymbol secondSmall
  have v₂:=v.prod v hr hr
  have stress:=(w.prod w hr hr).plus ((v₂.prod v₂ (by positivity) (by positivity)).scale (-1/2))
  have all:=((v₂.prod w (by positivity) hr).scale (-(5/2))).plus
    (v.prod (stress.mult primitiveSymbol primitiveSmall) hr (by positivity))
  simp only [id_eq] at all
  unfold angleRhs
  constructor
  · intro x hx
    apply (all.size x hx).trans_eq
    norm_num
    ring
  · intro x y hx hy
    apply (all.change x y hx hy).trans_eq
    apply congrArg (fun c:ℝ=>c*‖x-y‖)
    norm_num
    ring

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.rhs_bounds
