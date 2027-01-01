theory Rank_One_Relations
  imports "HOL-Analysis.Analysis"
begin

section \<open>Decompositions with \<open>d\<^sup>2\<close> rank-one terms\<close>

text \<open>Suppose that $\mathrm{Tr}(X)I+tX=\sum_kR_kXR_k^*$ on $M_d$ with $d^2$ matrices $R_k=x_ky_k^*$.
In coordinates this says $\sum_kx_kx_k^*\otimes y_ky_k^*=I+tF$, where $F$ is the flip.  The index $k$
runs over the type \<open>'d \<times> 'd\<close>, so the matrices below are square, and a one-sided inverse is a
two-sided inverse.  Each choice of the inverse gives a relation between the inner products.\<close>

definition cinner :: "complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex" where
  "cinner x y = (\<Sum>i\<in>UNIV. cnj (x $ i) * y $ i)"

definition square_decomposition ::
    "real \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> bool" where
  "square_decomposition t x y \<longleftrightarrow> (\<forall>i j k l.
     (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
       = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0))"

lemma cinner_commute: "cinner y x = cnj (cinner x y)"
  by (simp add: cinner_def mult.commute)

lemma right_inverse_imp_left_inverse:
  fixes f g :: "'n::finite \<Rightarrow> 'n \<Rightarrow> complex"
  assumes "\<And>p q. (\<Sum>m\<in>UNIV. f p m * g m q) = (if p = q then c else 0)" and c: "c \<noteq> 0"
  shows "(\<Sum>p\<in>UNIV. g m p * f p m') = (if m = m' then c else 0)"
proof -
  define A :: "complex ^ 'n ^ 'n" where "A = (\<chi> p m. f p m)"
  define B :: "complex ^ 'n ^ 'n" where "B = (\<chi> m p. g m p / c)"
  have "A ** B = mat 1"
    using assms by (simp add: A_def B_def matrix_matrix_mult_def mat_def vec_eq_iff flip: sum_divide_distrib)
  hence "B ** A = mat 1" by (simp add: matrix_left_right_inverse)
  hence "(B ** A) $ m $ m' = mat 1 $ m $ m'" by simp
  hence "(\<Sum>p\<in>UNIV. g m p * f p m') / c = (if m = m' then 1 else 0)"
    by (simp add: A_def B_def matrix_matrix_mult_def mat_def sum_divide_distrib)
  thus ?thesis using c by (simp add: field_simps split: if_splits)
qed

text \<open>The inverse of $I+tF$ is $(I-tF)/(1-t^2)$.\<close>

lemma flip_relation:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t: "t\<^sup>2 \<noteq> 1"
  shows "cinner (x m) (x m') * cinner (y m) (y m')
           - of_real t * (cinner (x m) (y m') * cinner (y m) (x m')) = (if m = m' then 1 - of_real t ^ 2 else 0)"
proof -
  define f where "f p m = x m $ fst p * y m $ snd p" for p m
  define g where "g m p = cnj (x m $ fst p) * cnj (y m $ snd p)
      - of_real t * (cnj (x m $ snd p) * cnj (y m $ fst p))" for m p
  have H: "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
       = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)" for i j k l
    using dec unfolding square_decomposition_def by blast
  have c: "1 - complex_of_real t ^ 2 \<noteq> 0"
    using t by (metis eq_iff_diff_eq_0 of_real_1 of_real_eq_iff of_real_power)
  have sel: "(if P then 1 else 0) + complex_of_real t * (if Q then 1 else 0)
      - of_real t * ((if Q then 1 else 0) + of_real t * (if P then 1 else 0))
        = (if P then 1 - complex_of_real t ^ 2 else 0)" for P Q
    by (cases P; cases Q) (simp_all add: power2_eq_square distrib_left)
  have "(\<Sum>m\<in>UNIV. f p m * g m q) = (if p = q then 1 - complex_of_real t ^ 2 else 0)" for p q
  proof (cases p, cases q)
    fix i j k l assume p: "p = (i, j)" and q: "q = (k, l)"
    have "(\<Sum>m\<in>UNIV. f p m * g m q) = (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
        - of_real t * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ l) * (y m $ j * cnj (y m $ k)))"
      unfolding sum_distrib_left sum_subtractf[symmetric]
      by (intro sum.cong refl) (simp add: f_def g_def p q right_diff_distrib mult_ac)
    also have "\<dots> = (if p = q then 1 - complex_of_real t ^ 2 else 0)"
      unfolding H p q prod.inject by (rule sel)
    finally show ?thesis .
  qed
  from right_inverse_imp_left_inverse[OF this c]
  have "(\<Sum>p\<in>UNIV. g m p * f p m') = (if m = m' then 1 - complex_of_real t ^ 2 else 0)" .
  moreover have "(\<Sum>p\<in>UNIV. g m p * f p m') = cinner (x m) (x m') * cinner (y m) (y m')
           - of_real t * (cinner (x m) (y m') * cinner (y m) (x m'))"
  proof -
    have "(\<Sum>p\<in>UNIV. g m p * f p m') = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. g m (i, j) * f (i, j) m')"
      by (simp add: sum.cartesian_product flip: UNIV_Times_UNIV)
    also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cnj (x m $ i) * x m' $ i) * (cnj (y m $ j) * y m' $ j))
        - of_real t * (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cnj (y m $ i) * x m' $ i) * (cnj (x m $ j) * y m' $ j))"
      unfolding sum_distrib_left sum_subtractf[symmetric]
      by (intro sum.cong refl) (simp add: f_def g_def left_diff_distrib right_diff_distrib mult_ac)
    also have "\<dots> = cinner (x m) (x m') * cinner (y m) (y m')
           - of_real t * (cinner (y m) (x m') * cinner (x m) (y m'))"
      unfolding cinner_def sum_product ..
    finally show ?thesis by (simp only: mult.commute[of "cinner (y m) (x m')"])
  qed
  ultimately show ?thesis by simp
qed

text \<open>The inverse of $A\mapsto\mathrm{Tr}(A)I+tA$ is $A\mapsto(A-\frac1{d+t}\mathrm{Tr}(A)I)/t$.\<close>

lemma trace_relation:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t: "t \<noteq> 0" and dt: "real CARD('d) + t \<noteq> 0"
  shows "(real CARD('d) + t) * (cinner (y m) (x m') * cinner (x m') (y m))
           = cinner (y m) (y m) * cinner (x m') (x m') + (if m = m' then t * (real CARD('d) + t) else 0)"
proof -
  define e where "e = complex_of_real (real CARD('d) + t)"
  have e0: "e \<noteq> 0" using dt unfolding e_def of_real_eq_0_iff .
  define f where "f p m = x m $ fst p * cnj (x m $ snd p)" for p m
  define g where "g m p = e * (y m $ snd p * cnj (y m $ fst p))
      - (if fst p = snd p then cinner (y m) (y m) else 0)" for m p
  have H: "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
       = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)" for i j k l
    using dec unfolding square_decomposition_def by blast
  have T: "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * cinner (y m) (y m)) = (if i = k then e else 0)" for i k
  proof -
    have "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * cinner (y m) (y m))
        = (\<Sum>j\<in>UNIV. \<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ j)))"
      unfolding cinner_def sum_distrib_left by (subst sum.swap) (simp only: mult_ac)
    also have "\<dots> = (\<Sum>j\<in>UNIV. (if i = k then 1 else 0) + (if j = i then (if i = k then of_real t else 0) else 0))"
      unfolding H by (intro sum.cong refl) auto
    also have "\<dots> = (if i = k then e else 0)" by (simp add: sum.distrib e_def)
    finally show ?thesis .
  qed
  have "(\<Sum>m\<in>UNIV. f p m * g m q) = (if p = q then e * of_real t else 0)" for p q
  proof (cases p, cases q)
    fix i k a b assume p: "p = (i, k)" and q: "q = (a, b)"
    have "(\<Sum>m\<in>UNIV. f p m * g m q)
        = e * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ b * cnj (y m $ a)))
        - (if a = b then (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * cinner (y m) (y m)) else 0)"
      unfolding sum_distrib_left
      by (cases "a = b") (simp_all add: f_def g_def p q right_diff_distrib mult_ac flip: sum_subtractf)
    also have "\<dots> = (if p = q then e * of_real t else 0)"
      unfolding H T p q by (auto simp: distrib_left)
    finally show ?thesis .
  qed
  from right_inverse_imp_left_inverse[OF this]
  have "(\<Sum>p\<in>UNIV. g m p * f p m') = (if m = m' then e * of_real t else 0)" using e0 t by simp
  moreover have "(\<Sum>p\<in>UNIV. g m p * f p m')
      = e * (cinner (y m) (x m') * cinner (x m') (y m)) - cinner (y m) (y m) * cinner (x m') (x m')"
  proof -
    have "(\<Sum>p\<in>UNIV. g m p * f p m') = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. g m (i, j) * f (i, j) m')"
      by (simp add: sum.cartesian_product flip: UNIV_Times_UNIV)
    also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. e * ((cnj (y m $ i) * x m' $ i) * (cnj (x m' $ j) * y m $ j)))
        - (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if i = j then cinner (y m) (y m) * (x m' $ i * cnj (x m' $ j)) else 0)"
      unfolding sum_subtractf[symmetric]
      by (intro sum.cong refl) (simp add: f_def g_def left_diff_distrib right_diff_distrib mult_ac)
    also have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. e * ((cnj (y m $ i) * x m' $ i) * (cnj (x m' $ j) * y m $ j)))
        = e * (cinner (y m) (x m') * cinner (x m') (y m))"
      unfolding cinner_def sum_product by (simp only: sum_distrib_left)
    also have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if i = j then cinner (y m) (y m) * (x m' $ i * cnj (x m' $ j)) else 0)
        = cinner (y m) (y m) * cinner (x m') (x m')"
      unfolding cinner_def[of "x m'"] sum_distrib_left by (simp add: mult_ac)
    finally show ?thesis .
  qed
  ultimately show ?thesis unfolding e_def by (simp add: algebra_simps split: if_splits)
qed

end
