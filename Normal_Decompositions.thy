theory Normal_Decompositions
  imports Decomposition_Phases
begin

section \<open>Normal form of a decomposition\<close>

text \<open>For $t\ne0$ and $-\frac1d\le t<1$ all products $\|x_k\|\|y_k\|$ are equal.  So we may take unit
vectors.  The phases can be chosen such that $\langle y_k,x_k\rangle=\nu$ for all $k$, and then
$\langle x_j,x_k\rangle\overline{\langle y_j,y_k\rangle}=\tau$ for $j\ne k$.\<close>

definition nu :: "real \<Rightarrow> real \<Rightarrow> real" where "nu d t = sqrt ((1 + t * d) / (d + t))"
definition tau :: "real \<Rightarrow> real \<Rightarrow> real" where "tau d t = t / (d + t)"

lemma raw_norms:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "norm_sq (x m) * norm_sq (y m) = (real CARD('d) + t) / real CARD('d)"
    and "(cmod (cinner (y m) (x m)))\<^sup>2 = (1 + t * real CARD('d)) / CARD('d)"
proof -
  let ?d = "real CARD('d)"
  have d2: "?d \<ge> 2" using d by simp
  have tm: "- 1 < t"
  proof (rule ccontr)
    assume "\<not> - 1 < t"
    hence "t * ?d \<le> (- 1) * ?d" using d2 by (intro mult_right_mono) auto
    thus False using tl d2 by linarith
  qed
  have dt: "?d + t > 0" using d2 tm by linarith
  have t2: "t\<^sup>2 \<noteq> 1" using tm t1 by (auto simp: power2_eq_1_iff)
  let ?w = "norm_sq (x m) * norm_sq (y m)" and ?p = "(cmod (cinner (y m) (x m)))\<^sup>2"
  have "complex_of_real (?w - t * ?p) = of_real (1 - t\<^sup>2)"
    using flip_relation[OF dec t2, of m m]
    unfolding cinner_self cinner_mult_flip cmod_cinner_commute[of "y m" "x m"] by simp
  hence e1: "?w - t * ?p = 1 - t\<^sup>2" by (simp only: of_real_eq_iff)
  have "complex_of_real ((?d + t) * ?p) = of_real (?w + t * (?d + t))"
    using trace_relation[OF dec t0, of m m] dt unfolding cinner_self cinner_mult_flip by (simp add: mult.commute)
  hence e2: "(?d + t) * ?p = ?w + t * (?d + t)" by (simp only: of_real_eq_iff)
  have "(?d + t) * ?w = (?d + t) * (1 - t\<^sup>2) + t * ((?d + t) * ?p)" using e1 by algebra
  hence "?w * ?d = ?d + t" unfolding e2 by (simp add: algebra_simps power2_eq_square)
  thus w: "?w = (?d + t) / ?d" using d2 by (simp add: field_simps)
  have "(?d + t) * ?p = (?d + t) * ((1 + t * ?d) / ?d)" unfolding e2 w using d2 by (simp add: field_simps)
  thus "?p = (1 + t * ?d) / ?d" by (rule mult_left_cancel[THEN iffD1, rotated]) (use dt in linarith)
qed

lemma raw_offdiagonal:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
    and jk: "j \<noteq> k"
  shows "cmod (cinner (x j) (x k) * cinner (y k) (y j)) = \<bar>t\<bar> / CARD('d)"
proof -
  let ?d = "real CARD('d)"
  have d2: "?d \<ge> 2" using d by simp
  have tm: "- 1 < t"
  proof (rule ccontr)
    assume "\<not> - 1 < t"
    hence "t * ?d \<le> (- 1) * ?d" using d2 by (intro mult_right_mono) auto
    thus False using tl d2 by linarith
  qed
  have dt: "?d + t > 0" using d2 tm by linarith
  have t2: "t\<^sup>2 \<noteq> 1" using tm t1 by (auto simp: power2_eq_1_iff)
  let ?c = "cmod (cinner (y k) (x j))" and ?c' = "cmod (cinner (y j) (x k))"
  have e: "(?d + t) * (cmod (cinner (y a) (x b)))\<^sup>2 = norm_sq (y a) * norm_sq (x b)" if "a \<noteq> b" for a b
  proof -
    have "complex_of_real ((?d + t) * (cmod (cinner (y a) (x b)))\<^sup>2) = of_real (norm_sq (y a) * norm_sq (x b))"
      using trace_relation[OF dec t0, of a b] dt that unfolding cinner_self cinner_mult_flip by simp
    thus ?thesis by (simp only: of_real_eq_iff)
  qed
  have "((?d + t) * ?c\<^sup>2) * ((?d + t) * ?c'\<^sup>2)
      = (norm_sq (x j) * norm_sq (y j)) * (norm_sq (x k) * norm_sq (y k))"
    using jk by (simp add: e mult_ac)
  also have "\<dots> = ((?d + t) / ?d)\<^sup>2"
    unfolding raw_norms(1)[OF dec t0 t1 tl d] by (simp add: power2_eq_square)
  finally have "((?d + t) * (?c * ?c'))\<^sup>2 = ((?d + t) / ?d)\<^sup>2" by (simp add: power2_eq_square mult_ac)
  hence "(?d + t) * (?c * ?c') = (?d + t) / ?d" using dt d2 by (simp add: power2_eq_iff_nonneg)
  hence "(?d + t) * (?c * ?c') = (?d + t) * (1 / ?d)" by simp
  hence c: "?c * ?c' = 1 / ?d" by (rule mult_left_cancel[THEN iffD1, rotated]) (use dt in linarith)
  have "cinner (x j) (x k) * cinner (y j) (y k) = of_real t * (cinner (x j) (y k) * cinner (y j) (x k))"
    using flip_relation[OF dec t2, of j k] jk by simp
  hence "cmod (cinner (x j) (x k)) * cmod (cinner (y j) (y k)) = \<bar>t\<bar> * (cmod (cinner (x j) (y k)) * ?c')"
    by (metis norm_mult norm_of_real)
  thus ?thesis unfolding norm_mult cmod_cinner_commute[of "y k" "y j"] cmod_cinner_commute[of "x j" "y k"] c by simp
qed

lemma decomposition_phases:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "\<exists>\<theta>. (\<forall>k. cmod (\<theta> k) = 1) \<and>
     (\<forall>k. cinner (y k) (x k) = of_real (sqrt ((1 + t * real CARD('d)) / CARD('d))) * \<theta> k) \<and>
     (\<forall>j k. j \<noteq> k \<longrightarrow> cinner (x j) (x k) * cinner (y k) (y j) = of_real (t / CARD('d)) * (cnj (\<theta> j) * \<theta> k))"
proof (cases "1 + t * real CARD('d) = 0")
  case False
  let ?d = "real CARD('d)" and ?r = "sqrt ((1 + t * real CARD('d)) / CARD('d))"
  have d0: "?d > 0" by simp
  have r0: "?r > 0" using False tl by simp
  have nn: "0 \<le> (1 + t * ?d) / ?d" using tl by simp
  have r2: "?r * ?r = (1 + t * ?d) / ?d" by (simp only: real_sqrt_mult_self abs_of_nonneg[OF nn])
  define \<theta> where "\<theta> k = cinner (y k) (x k) / of_real ?r" for k
  have rc: "complex_of_real ?r \<noteq> 0" unfolding of_real_eq_0_iff using r0 by linarith
  have p: "cinner (y k) (x k) = of_real ?r * \<theta> k" for k
    unfolding \<theta>_def times_divide_eq_right by (rule nonzero_mult_div_cancel_left[OF rc, symmetric])
  have c: "cmod (cinner (y k) (x k)) = ?r" for k
    by (rule real_sqrt_unique[OF raw_norms(2)[OF dec t0 t1 tl d] norm_ge_zero, symmetric])
  have u: "cmod (\<theta> k) = 1" for k 
    unfolding \<theta>_def norm_divide c norm_of_real abs_of_pos[OF r0] by (rule divide_self) (use r0 in linarith)
  have "cinner (x j) (x k) * cinner (y k) (y j) = of_real (t / ?d) * (cnj (\<theta> j) * \<theta> k)" if "j \<noteq> k" for j k
  proof -
    have "(1 + t * ?d) * (cinner (x j) (x k) * cinner (y k) (y j)) = of_real t * (cinner (x j) (y j) * cinner (y k) (x k))"
      using omega_relation[OF dec, of j k] False that by simp
    also have "cinner (x j) (y j) * cinner (y k) (x k) = of_real (?r * ?r) * (cnj (\<theta> j) * \<theta> k)"
      unfolding cinner_commute[of "y j" "x j", symmetric] cinner_commute[of "x j" "y j"] p
        of_real_mult complex_cnj_mult complex_cnj_complex_of_real by (simp only: mult_ac)
    finally have "of_real (1 + t * ?d) * (cinner (x j) (x k) * cinner (y k) (y j))
        = of_real (1 + t * ?d) * (of_real (t / ?d) * (cnj (\<theta> j) * \<theta> k))"
      unfolding r2 by (simp add: field_simps)
    thus ?thesis by (rule mult_left_cancel[THEN iffD1, rotated]) (use False in \<open>simp only: of_real_eq_0_iff not_False_eq_True\<close>)
  qed
  thus ?thesis using p u by blast
next
  case True
  let ?d = "real CARD('d)"
  have d0: "?d > 0" by simp
  have td: "t = - 1 / ?d" using True d0 by (simp add: field_simps)
  have p: "cinner (y k) (x k) = 0" for k using raw_norms(2)[OF dec t0 t1 tl d, of k] True by simp
  define G where "G j k = cinner (x j) (x k) * cinner (y k) (y j)" for j k
  define K where "K j k = (if j = k then 1 else 0) - G j k" for j k
  have GG: "(\<Sum>l\<in>UNIV. G j l * G l k) = G j k" for j k
    using omega_gram_square[OF dec, of j k] unfolding p G_def by (simp add: mult_ac)
  have KK: "(\<Sum>l\<in>UNIV. K j l * K l k) = K j k" for j k
  proof -
    have "(\<Sum>l\<in>UNIV. K j l * K l k) = (\<Sum>l\<in>UNIV. (if l = j then K j k else 0) - (if l = k then G j l else 0) + G j l * G l k)"
      by (intro sum.cong refl) (auto simp: K_def algebra_simps)
    also have "\<dots> = K j k - G j k + G j k"
      unfolding sum.distrib sum_subtractf GG by simp
    finally show ?thesis by simp
  qed
  have Gd: "G k k = of_real ((?d + t) / ?d)" for k
  proof -
    have "G k k = of_real (norm_sq (x k) * norm_sq (y k))" by (simp add: G_def cinner_self)
    thus ?thesis unfolding raw_norms(1)[OF dec t0 t1 tl d] .
  qed
  have Kn: "cmod (K j k) = 1 / ?d\<^sup>2" for j k
  proof (cases "j = k")
    case True
    have "K j k = of_real (1 - (?d + t) / ?d)" by (simp add: K_def True Gd)
    also have "1 - (?d + t) / ?d = 1 / ?d\<^sup>2" using d0 by (simp add: td field_simps power2_eq_square)
    finally show ?thesis by (simp add: norm_divide norm_power)
  next
    case False
    have "\<bar>t\<bar> / ?d = 1 / ?d\<^sup>2" using d0 by (simp add: td field_simps power2_eq_square)
    thus ?thesis using raw_offdiagonal[OF dec t0 t1 tl d False] False by (simp add: K_def G_def)
  qed
  have n: "real CARD('d \<times> 'd) = ?d\<^sup>2" by (simp add: power2_eq_square)
  have K3: "K j l * K l k = K j k / of_real (?d\<^sup>2)" for j l k
  proof -
    have "cmod (K j l * K l k) = cmod (K j k) / real CARD('d \<times> 'd)" for l
      unfolding norm_mult Kn n by (simp add: power2_eq_square)
    hence "K j l * K l k = K j k / of_nat CARD('d \<times> 'd)" by (rule equal_terms[OF KK])
    thus ?thesis unfolding n[symmetric] by simp
  qed
  have Kc: "cnj (K j k) = K k j" for j k
    unfolding K_def G_def by (auto simp: cinner_commute[symmetric] mult.commute)
  obtain b :: "'d \<times> 'd" where True by blast
  define \<theta> where "\<theta> k = of_real (?d\<^sup>2) * K b k" for k
  have u: "cmod (\<theta> k) = 1" for k unfolding \<theta>_def norm_mult Kn norm_of_real using d0 by simp
  have "G j k = of_real (t / ?d) * (cnj (\<theta> j) * \<theta> k)" if "j \<noteq> k" for j k
  proof -
    have "cnj (\<theta> j) * \<theta> k = of_real (?d\<^sup>2) * of_real (?d\<^sup>2) * (K j b * K b k)"
      unfolding \<theta>_def complex_cnj_mult Kc complex_cnj_complex_of_real by (simp only: mult_ac)
    also have "\<dots> = of_real (?d\<^sup>2) * K j k" unfolding K3 using d0 by (simp add: power2_eq_square)
    also have "K j k = - G j k" using that by (simp add: K_def)
    finally show ?thesis using d0 by (simp add: td field_simps power2_eq_square)
  qed
  thus ?thesis unfolding p True G_def using u by (intro exI[of _ \<theta>]) auto
qed

subsection \<open>The normal form\<close>

definition normal_decomposition ::
    "real \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd) \<Rightarrow> ('d \<times> 'd \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> bool" where
  "normal_decomposition t x y \<longleftrightarrow>
     (\<forall>k. cinner (x k) (x k) = 1 \<and> cinner (y k) (y k) = 1 \<and> cinner (y k) (x k) = of_real (nu CARD('d) t)) \<and>
     (\<forall>j k. j \<noteq> k \<longrightarrow> cinner (x j) (x k) * cinner (y k) (y j) = of_real (tau CARD('d) t)) \<and>
     (\<forall>i j k l. of_real (real CARD('d) + t) * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
        = of_real CARD('d) * ((if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)))"

lemma normal_decompositionD:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes "normal_decomposition t x y"
  shows "cinner (x k) (x k) = 1" "cinner (y k) (y k) = 1" "cinner (y k) (x k) = of_real (nu CARD('d) t)"
    and "j \<noteq> k \<Longrightarrow> cinner (x j) (x k) * cinner (y k) (y j) = of_real (tau CARD('d) t)"
    and "of_real (real CARD('d) + t) * (\<Sum>m\<in>UNIV. x m $ a * cnj (x m $ c) * (y m $ b * cnj (y m $ e)))
        = of_real CARD('d) * ((if a = c \<and> b = e then 1 else 0) + of_real t * (if a = e \<and> b = c then 1 else 0))"
  using assms unfolding normal_decomposition_def by blast+

theorem normal_decomposition_multiples:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "\<exists>a b. (\<forall>k. a k \<noteq> 0 \<and> b k \<noteq> 0) \<and> normal_decomposition t (\<lambda>k. a k *s x k) (\<lambda>k. b k *s y k)"
proof -
  let ?d = "real CARD('d)" and ?w = "(real CARD('d) + t) / real CARD('d)"
  have d2: "?d \<ge> 2" using d by simp
  have "- 1 < t"
  proof (rule ccontr)
    assume "\<not> - 1 < t"
    hence "t * ?d \<le> (- 1) * ?d" using d2 by (intro mult_right_mono) auto
    thus False using tl d2 by linarith
  qed
  hence dt: "?d + t > 0" using d2 by linarith
  hence w0: "?w > 0" using d2 by simp
  note w = raw_norms(1)[OF dec t0 t1 tl d]
  have pos: "norm_sq (x k) > 0" "norm_sq (y k) > 0" for k
  proof -
    have "norm_sq (x k) * norm_sq (y k) \<noteq> 0" using w[of k] w0 by linarith
    thus "norm_sq (x k) > 0" "norm_sq (y k) > 0"
      using norm_sq_nonneg[of "x k"] norm_sq_nonneg[of "y k"] by (simp_all add: less_le)
  qed
  define p q where "p k = 1 / sqrt (norm_sq (x k))" and "q k = 1 / sqrt (norm_sq (y k))" for k
  have p2: "p k * p k * norm_sq (x k) = 1" and q2: "q k * q k * norm_sq (y k) = 1" for k
    using pos[of k] by (simp_all add: p_def q_def)
  have pq: "p k * q k = 1 / sqrt ?w" for k
    unfolding w[of k, symmetric] real_sqrt_mult p_def q_def by simp
  have pq2: "(p k * q k) * (p j * q j) = 1 / ?w" for j k
    unfolding pq by (simp only: times_divide_times_eq mult_1 real_sqrt_mult_self abs_of_pos[OF w0])
  obtain \<theta> where u: "\<And>k. cmod (\<theta> k) = 1"
    and yx: "\<And>k. cinner (y k) (x k) = of_real (sqrt ((1 + t * ?d) / ?d)) * \<theta> k"
    and off: "\<And>j k. j \<noteq> k \<Longrightarrow> cinner (x j) (x k) * cinner (y k) (y j) = of_real (t / ?d) * (cnj (\<theta> j) * \<theta> k)"
    using decomposition_phases[OF dec t0 t1 tl d] by blast
  have u2: "\<theta> k * cnj (\<theta> k) = 1" for k using u[of k] by (simp only: complex_norm_square[symmetric]) simp
  define x' where "x' k = (cnj (\<theta> k) * of_real (p k)) *s x k" for k
  define y' where "y' k = of_real (q k) *s y k" for k
  have 1: "cinner (x' k) (x' k) = 1" for k
  proof -
    have "cinner (x' k) (x' k) = (\<theta> k * cnj (\<theta> k)) * of_real (p k * p k * norm_sq (x k))"
      unfolding x'_def cinner_scale_left cinner_scale_right unfolding cinner_self by simp
    thus ?thesis unfolding u2 p2 by simp
  qed
  have 2: "cinner (y' k) (y' k) = 1" for k
  proof -
    have "cinner (y' k) (y' k) = of_real (q k * q k * norm_sq (y k))"
      unfolding y'_def cinner_scale_left cinner_scale_right unfolding cinner_self by simp
    thus ?thesis unfolding q2 by simp
  qed
  have 3: "cinner (y' k) (x' k) = of_real (nu ?d t)" for k
  proof -
    have "cinner (y' k) (x' k) = (\<theta> k * cnj (\<theta> k)) * of_real ((p k * q k) * sqrt ((1 + t * ?d) / ?d))"
      unfolding x'_def y'_def cinner_scale_left cinner_scale_right yx by simp
    also have "(p k * q k) * sqrt ((1 + t * ?d) / ?d) = nu ?d t"
      unfolding pq nu_def real_sqrt_divide using d2 by simp
    finally show ?thesis unfolding u2 by simp
  qed
  have 4: "cinner (x' j) (x' k) * cinner (y' k) (y' j) = of_real (tau ?d t)" if "j \<noteq> k" for j k
  proof -
    have "cinner (x' j) (x' k) * cinner (y' k) (y' j)
        = (\<theta> j * cnj (\<theta> k)) * of_real ((p k * q k) * (p j * q j)) * (cinner (x j) (x k) * cinner (y k) (y j))"
      unfolding x'_def y'_def cinner_scale_left cinner_scale_right by simp
    also have "\<dots> = (\<theta> j * cnj (\<theta> j)) * (\<theta> k * cnj (\<theta> k)) * of_real (1 / ?w * (t / ?d))"
      unfolding off[OF that] pq2 by simp
    also have "1 / ?w * (t / ?d) = tau ?d t" using d2 by (simp add: tau_def)
    finally show ?thesis unfolding u2 by simp
  qed
  have 5: "of_real (?d + t) * (\<Sum>m\<in>UNIV. x' m $ i * cnj (x' m $ k) * (y' m $ j * cnj (y' m $ l)))
        = of_real ?d * ((if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0))" for i j k l
  proof -
    have "x' m $ i * cnj (x' m $ k) * (y' m $ j * cnj (y' m $ l))
        = (\<theta> m * cnj (\<theta> m)) * of_real ((p m * q m) * (p m * q m)) * (x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))" for m
      unfolding x'_def y'_def by simp
    hence "(\<Sum>m\<in>UNIV. x' m $ i * cnj (x' m $ k) * (y' m $ j * cnj (y' m $ l)))
        = of_real (1 / ?w) * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))"
      unfolding u2 pq2 by (simp add: sum_distrib_left)
    hence "of_real (?d + t) * (\<Sum>m\<in>UNIV. x' m $ i * cnj (x' m $ k) * (y' m $ j * cnj (y' m $ l)))
        = of_real ((?d + t) * (1 / ?w)) * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))"
      by (simp only: of_real_mult mult.assoc)
    also have "(?d + t) * (1 / ?w) = ?d" using dt d2 by simp
    finally show ?thesis unfolding square_decompositionD[OF dec] .
  qed
  have "normal_decomposition t x' y'"
    unfolding normal_decomposition_def using 1 2 3 4 5 by simp
  moreover have "cnj (\<theta> k) * of_real (p k) \<noteq> 0 \<and> complex_of_real (q k) \<noteq> 0" for k
    using u[of k] pos[of k] by (auto simp: p_def q_def)
  ultimately show ?thesis unfolding x'_def y'_def
    by (intro exI[of _ "\<lambda>k. cnj (\<theta> k) * of_real (p k)"] exI[of _ "\<lambda>k. of_real (q k)"]) blast
qed

corollary normal_decomposition_exists:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes "square_decomposition t x y" and "t \<noteq> 0" and "t < 1" and "- 1 \<le> t * real CARD('d)" and "CARD('d) \<ge> 2"
  shows "\<exists>x' y' :: 'd \<times> 'd \<Rightarrow> complex ^ 'd. normal_decomposition t x' y'"
  using normal_decomposition_multiples[OF assms] by blast

end
