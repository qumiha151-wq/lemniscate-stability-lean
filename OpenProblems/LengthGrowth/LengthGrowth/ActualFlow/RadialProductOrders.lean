import LengthGrowth.ActualFlow.RadialGroupedProduct

noncomputable section
open Finset
namespace LengthGrowth.RadialWiener

private theorem factor_bound (v M:ℝ) (cap:weight v≤M) (j:ℕ) :
    |v|^j≤weight v*M^(j-1) := by
  cases j with
  | zero => simp [weight]
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ]
    have h:|v|≤M:=(by unfold weight;linarith : |v|≤weight v).trans cap
    calc
      |v|^k*|v|≤M^k*weight v:=mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) (by unfold weight;linarith)
        (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans h) _)
      _=weight v*M^k:=mul_comm _ _

/-- The output derivative and the excess input derivatives can all be
charged to a single largest-frequency factor with four extra powers. -/
theorem tuple_orders (q d : ℕ) {k:ℕ} (hk:0<k) (v:Fin k→ℝ) (j:Fin k→ℕ)
    (ord:∑i,(j i-1)≤d) :
    weight (∑i,v i)^q*(∏i,|v i|^(j i))≤
      (k:ℝ)^q*(∑i,weight (v i)^(q+d))*(∏i,weight (v i)) := by
  classical
  let : Nonempty (Fin k):=⟨⟨0,hk⟩⟩
  obtain ⟨a,_,hm⟩:=Finset.exists_max_image (univ:Finset (Fin k)) (fun i=>weight (v i)) univ_nonempty
  let M:=weight (v a)
  have cap (i:Fin k):weight (v i)≤M:=hm i (mem_univ i)
  have pos(i:Fin k):0≤weight (v i):=by unfold weight;positivity
  have m1:1≤M:=by dsimp [M,weight];linarith [abs_nonneg (v a)]
  have out:weight (∑i,v i)≤(k:ℝ)*M:=calc
    weight (∑i,v i)≤1+∑i,|v i|:=by unfold weight;grind [abs_sum_le_sum_abs]
    _≤∑i,weight (v i):=by
      simp only [weight,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      have K:(1:ℝ)≤k:=by exact_mod_cast hk
      linarith
    _≤∑_:Fin k,M:=sum_le_sum (fun i _=>cap i)
    _=(k:ℝ)*M:=by simp
  have pr:∏i,|v i|^(j i)≤(∏i,weight (v i))*M^d:=calc
    _≤∏i,weight (v i)*M^(j i-1):=prod_le_prod (fun _ _=>by positivity) (fun i _=>factor_bound _ _ (cap i) _)
    _=(∏i,weight (v i))*M^(∑i,(j i-1)):=by rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m1 ord) (prod_nonneg (fun i _=>pos i))
  have mx:M^(q+d)≤∑i,weight (v i)^(q+d):=single_le_sum (fun i _=>pow_nonneg (pos i) _) (mem_univ a)
  have qo := pow_le_pow_left₀ (show 0≤weight (∑i,v i) by unfold weight; positivity) out q
  calc
    _ ≤ ((k:ℝ)*M)^q*((∏i,weight (v i))*M^d) := mul_le_mul qo pr
      (prod_nonneg (fun _ _=>by positivity)) (pow_nonneg (mul_nonneg (by positivity) ((pos a):0≤M)) _)
    _ = (k:ℝ)^q*M^(q+d)*(∏i,weight (v i)) := by rw [mul_pow,pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mx (by positivity)) (prod_nonneg (fun i _=>pos i))

private theorem tuple_hasSum {ι:Type*} (k:ℕ) (b:Fin k→ι→ℝ)
    (pos:∀i x,0≤b i x) (summable:∀i,Summable (b i)) :
    HasSum (fun f:Fin k→ι=>∏i,b i (f i)) (∏i,∑'x,b i x) := by
  classical
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let B:=fun f:Fin k→ι=>∏i,b i.succ (f i)
    have tail:=ih (fun i=>b i.succ) (fun i=>pos i.succ) (fun i=>summable i.succ)
    have tb:Summable B:=tail.summable
    have all:Summable (fun z:ι×(Fin k→ι)=>b 0 z.1*B z.2):=
      (summable 0).mul_of_nonneg tb (pos 0) (fun f=>prod_nonneg (fun i _=>pos i.succ _))
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _:Fin (k+1)=>ι)).hasSum_iff.mp
    have h:=all.hasSum
    rw [←(summable 0).tsum_mul_tsum tb all,show (∑'f,B f)=_ from tail.tsum_eq] at h
    simpa only [Function.comp_def,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ] using h

private theorem marked_hasSum {ι:Type*} {k:ℕ} (a:Fin (k+1)) (w b:ι→ℝ)
    (wp:∀x,0≤w x) (bp:∀x,0≤b x) (low:Summable b) (high:Summable (fun x=>w x*b x)) :
    HasSum (fun f:Fin (k+1)→ι=>w (f a)*(∏i,b (f i))) ((∑'x,w x*b x)*(∑'x,b x)^k) := by
  let c:=fun (i:Fin (k+1)) (x:ι)=>if i=a then w x*b x else b x
  have cp (i) (x):0≤c i x:=by
    dsimp [c]
    split
    · exact mul_nonneg (wp x) (bp x)
    · exact bp x
  have cs(i):Summable (c i):=by by_cases hi:i=a <;> simp only [c,hi,if_true,if_false] <;> assumption
  have h:=tuple_hasSum (k+1) c cp cs
  have eqf (f:Fin (k+1)→ι) : (∏i,c i (f i))=w (f a)*(∏i,b (f i)) := by
    rw [Fin.prod_univ_succAbove (fun i=>b (f i)) a,Fin.prod_univ_succAbove (fun i=>c i (f i)) a]
    simp [c,Fin.succAbove_ne,mul_assoc]
  simp_rw [eqf] at h
  rw [Fin.prod_univ_succAbove _ a] at h
  simpa [c,Fin.succAbove_ne] using h

/-- Absolute summability and the tame bound for full Fourier series,
including unsymmetrical infinite spectra and arbitrary cover frequencies. -/
theorem series_orders (q d : ℕ) {ι:Type*} {k:ℕ} (freq A:ι→ℝ) (positive:∀x,0≤A x)
    (low:Summable (fun x=>weight (freq x)*A x))
    (high:Summable (fun x=>weight (freq x)^(q+d+1)*A x))
    (j:Fin (k+1)→ℕ) (ord:∑i,(j i-1)≤d) :
    let g:=fun f:Fin (k+1)→ι=>weight (∑i,freq (f i))^q*(∏i,|freq (f i)|^(j i)*A (f i))
    Summable g ∧ (∑'f,g f)≤((k+1:ℕ):ℝ)^(q+1)*(∑'x,weight (freq x)^(q+d+1)*A x)*(∑'x,weight (freq x)*A x)^k := by
  classical
  dsimp only
  let N:ℝ:=k+1
  let w:=fun x=>weight (freq x)
  let b:=fun x=>w x*A x
  let v:=fun x=>w x^(q+d)
  have wp(x):0≤w x:=by dsimp [w,weight];positivity
  have eq:(fun x=>v x*b x)=(fun x=>weight (freq x)^(q+d+1)*A x):=by funext x;dsimp [v,b,w];rw [pow_succ];ring
  have vb:Summable (fun x=>v x*b x):=eq ▸ high
  have marked (a:Fin (k+1)):=marked_hasSum a v b (fun x=>pow_nonneg (wp x) _) (fun x=>mul_nonneg (wp x) (positive x)) low vb
  have major:= (hasSum_sum (s:=(univ:Finset (Fin (k+1)))) (fun i _=>marked i)).mul_left (N^q)
  have bound (f:Fin (k+1)→ι) : weight (∑i,freq (f i))^q*(∏i,|freq (f i)|^(j i)*A (f i))≤
      N^q*∑a,v (f a)*(∏i,b (f i)) := by
    have h:=tuple_orders q d (Nat.succ_pos k) (fun i=>freq (f i)) j ord
    have h':=mul_le_mul_of_nonneg_right h (Finset.prod_nonneg (s:=univ) (f:=fun i=>A (f i)) (fun i _=>positive _))
    rw [←Finset.sum_mul]
    dsimp [N,v,b,w]
    simpa only [prod_mul_distrib,Nat.cast_succ,mul_assoc] using h'
  have p (f:Fin (k+1)→ι):0≤weight (∑i,freq (f i))^q*(∏i,|freq (f i)|^(j i)*A (f i)) :=
    mul_nonneg (by unfold weight;positivity) (prod_nonneg (fun i _=>mul_nonneg (by positivity) (positive _)))
  have hg:=Summable.of_nonneg_of_le p bound major.summable
  refine ⟨hg,?_⟩
  calc
    _≤_:=hg.tsum_le_tsum bound major.summable
    _=_:=by
      rw [major.tsum_eq,eq]
      simp [N,b,w,pow_succ,mul_assoc]


/-- The actual complex output coefficient, obtained by adding every tuple
with its specified integer output frequency, satisfies the tame bound. -/
theorem angular_product_orders (q d : ℕ) {k : ℕ} (m : ℝ) (a : ℤ → ℂ) (j : Fin (k+1) → ℕ)
    (ord : ∑i,(j i-1) ≤ d)
    (low : Summable (fun n => weight (coverFreq m n)*‖a n‖))
    (high : Summable (fun n => weight (coverFreq m n)^(q+d+1)*‖a n‖)) :
    let c := groupedCoefficient (fun f : Fin (k+1) → ℤ => ∑i,f i) (tupleCoefficient m a j)
    Summable (fun n => weight (coverFreq m n)^q*‖c n‖) ∧
    (∑'n,weight (coverFreq m n)^q*‖c n‖) ≤ ((k+1:ℕ):ℝ)^(q+1) *
        (∑'n,weight (coverFreq m n)^(q+d+1)*‖a n‖)*(∑'n,weight (coverFreq m n)*‖a n‖)^k := by
  let idx := fun f : Fin (k+1) → ℤ => ∑i,f i
  have eq (f : Fin (k+1) → ℤ) :
      weight (∑i,coverFreq m (f i))^q * (∏i,|coverFreq m (f i)|^(j i)*‖a (f i)‖) =
        weight (coverFreq m (idx f))^q*‖tupleCoefficient m a j f‖ := by
    simp only [idx,coverFreq,tupleCoefficient,Int.cast_sum,Finset.sum_div,norm_prod,norm_mul,norm_pow,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
  obtain ⟨s,budget⟩  := series_orders q d (coverFreq m) (fun n => ‖a n‖) (fun n => norm_nonneg _) low high j ord
  simp_rw [eq] at s budget
  have result := grouped_weighted_bound idx (fun n => weight (coverFreq m n)^q)
    (fun n => one_le_pow₀ (show 1≤weight (coverFreq m n) by unfold weight; linarith [abs_nonneg (coverFreq m n)])) (tupleCoefficient m a j) s
  exact ⟨result.1,result.2.trans budget⟩


end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.angular_product_orders

