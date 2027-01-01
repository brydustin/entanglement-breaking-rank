theory Vanishing_Sums
  imports Normal_Decompositions
begin

section \<open>Sums over a normal decomposition\<close>

subsection \<open>Tensors with vanishing norm\<close>

lemma sum_cmod_sq_zero:
  fixes T :: "'a::finite \<Rightarrow> complex"
  assumes "(\<Sum>a\<in>UNIV. T a * cnj (T a)) = 0"
  shows "T a = 0"
proof -
  have "complex_of_real (\<Sum>a\<in>UNIV. (cmod (T a))\<^sup>2) = 0"
    using assms by (simp only: of_real_sum complex_norm_square)
  hence "(\<Sum>a\<in>UNIV. (cmod (T a))\<^sup>2) = 0" by (simp only: of_real_eq_0_iff)
  thus ?thesis by (simp add: sum_nonneg_eq_0_iff)
qed

text \<open>The norm of $\sum_ku_k\otimes\bar l_k$ is a sum of products of inner products.\<close>

lemma tensor_sum_zero:
  fixes u :: "'k::finite \<Rightarrow> 'a::finite \<Rightarrow> complex" and l :: "'k \<Rightarrow> 'b::finite \<Rightarrow> complex"
  assumes "(\<Sum>k\<in>UNIV. \<Sum>k'\<in>UNIV. (\<Sum>a\<in>UNIV. u k a * cnj (u k' a)) * (\<Sum>b\<in>UNIV. cnj (l k b) * l k' b)) = 0"
  shows "(\<Sum>k\<in>UNIV. u k a * cnj (l k b)) = 0"
proof -
  define T where "T = (\<lambda>p :: 'a \<times> 'b. \<Sum>k\<in>UNIV. u k (fst p) * cnj (l k (snd p)))"
  have "(\<Sum>p\<in>UNIV. T p * cnj (T p))
      = (\<Sum>p\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>k'\<in>UNIV. (u k (fst p) * cnj (u k' (fst p))) * (cnj (l k (snd p)) * l k' (snd p)))"
    unfolding T_def cnj_sum complex_cnj_mult complex_cnj_cnj sum_product by (simp only: mult_ac)
  also have "\<dots> = (\<Sum>k\<in>UNIV. \<Sum>k'\<in>UNIV. \<Sum>p\<in>UNIV. (u k (fst p) * cnj (u k' (fst p))) * (cnj (l k (snd p)) * l k' (snd p)))"
    by (rule sum_rotate)
  also have "\<dots> = (\<Sum>k\<in>UNIV. \<Sum>k'\<in>UNIV. (\<Sum>a\<in>UNIV. u k a * cnj (u k' a)) * (\<Sum>b\<in>UNIV. cnj (l k b) * l k' b))"
    unfolding sum_product by (intro sum.cong refl) (simp only: sum_pair fst_conv snd_conv)
  also have "\<dots> = 0" by (rule assms)
  finally have "T (a, b) = 0" by (rule sum_cmod_sq_zero)
  thus ?thesis by (simp add: T_def)
qed

subsection \<open>The relations between the inner products\<close>

lemma normal_relations:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t2: "t\<^sup>2 \<noteq> 1" and dt: "real CARD('d) + t > 0"
    and jk: "j \<noteq> k"
  shows "cinner (x j) (x k) * cinner (y j) (y k) = of_real t * (cinner (x j) (y k) * cinner (y j) (x k))"
    and "(cmod (cinner (y j) (x k)))\<^sup>2 = 1 / (real CARD('d) + t)"
    and "(cmod (cinner (x j) (y k)))\<^sup>2 = 1 / (real CARD('d) + t)"
proof -
  let ?d = "real CARD('d)"
  define r where "r = sqrt ((?d + t) / ?d)"
  have r2: "r * r = (?d + t) / ?d" and r0: "r > 0" using dt by (simp_all add: r_def)
  define z where "z k = of_real r *s x k" for k
  have dec: "square_decomposition t z y"
    unfolding square_decomposition_def
  proof (intro allI)
    fix i j k l :: 'd
    have "of_real ?d * (\<Sum>m\<in>UNIV. z m $ i * cnj (z m $ k) * (y m $ j * cnj (y m $ l)))
        = of_real (?d * (r * r)) * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))"
      unfolding sum_distrib_left z_def by (simp add: mult_ac)
    also have "?d * (r * r) = ?d + t" unfolding r2 by simp
    also have "of_real (?d + t) * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ l)))
        = of_real ?d * ((if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0))"
      by (rule normal_decompositionD(5)[OF N])
    finally show "(\<Sum>m\<in>UNIV. z m $ i * cnj (z m $ k) * (y m $ j * cnj (y m $ l)))
        = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0)"
      by (rule mult_left_cancel[THEN iffD1, rotated]) simp
  qed
  have r1: "complex_of_real (r * r) \<noteq> 0" using r0 by simp
  have "of_real (r * r) * (cinner (x j) (x k) * cinner (y j) (y k))
      = of_real (r * r) * (of_real t * (cinner (x j) (y k) * cinner (y j) (x k)))"
    using flip_relation[OF dec t2, of j k] jk unfolding z_def cinner_scale_left cinner_scale_right by (simp add: mult_ac)
  thus "cinner (x j) (x k) * cinner (y j) (y k) = of_real t * (cinner (x j) (y k) * cinner (y j) (x k))"
    by (rule mult_left_cancel[THEN iffD1, rotated]) (rule r1)
  note one = normal_decompositionD(1,2)[OF N]
  have c: "(cmod (cinner (y a) (x b)))\<^sup>2 = 1 / (?d + t)" if "a \<noteq> b" for a b
  proof -
    have "of_real (r * r) * (of_real (?d + t) * (cinner (y a) (x b) * cinner (x b) (y a))) = of_real (r * r) * 1"
      using trace_relation[OF dec t0, of a b] dt that unfolding z_def cinner_scale_left cinner_scale_right one
      by (simp add: mult_ac)
    hence "of_real (?d + t) * (cinner (y a) (x b) * cinner (x b) (y a)) = 1"
      by (rule mult_left_cancel[THEN iffD1, rotated]) (rule r1)
    hence "complex_of_real ((?d + t) * (cmod (cinner (y a) (x b)))\<^sup>2) = of_real 1"
      unfolding cinner_mult_flip by simp
    hence "(?d + t) * (cmod (cinner (y a) (x b)))\<^sup>2 = 1" by (simp only: of_real_eq_iff)
    thus ?thesis using dt by (simp add: field_simps)
  qed
  show "(cmod (cinner (y j) (x k)))\<^sup>2 = 1 / (?d + t)" by (rule c[OF jk])
  show "(cmod (cinner (x j) (y k)))\<^sup>2 = 1 / (?d + t)"
    unfolding cmod_cinner_commute[of "x j" "y k"] by (rule c[OF jk[symmetric]])
qed

lemma normal_decomposition_swap:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y"
  shows "normal_decomposition t y x"
  unfolding normal_decomposition_def
proof (intro conjI allI impI)
  note D = normal_decompositionD[OF N]
  fix k show "cinner (y k) (y k) = 1" "cinner (x k) (x k) = 1" by (rule D)+
  show "cinner (x k) (y k) = of_real (nu CARD('d) t)"
    unfolding cinner_commute[of "x k" "y k"] D(3) by simp
next
  note D = normal_decompositionD[OF N]
  fix j k :: "'d \<times> 'd" assume "j \<noteq> k"
  hence "cinner (x k) (x j) * cinner (y j) (y k) = of_real (tau CARD('d) t)" using D(4)[of k j] by blast
  thus "cinner (y j) (y k) * cinner (x k) (x j) = of_real (tau CARD('d) t)" by (simp only: mult.commute)
next
  note D = normal_decompositionD[OF N]
  fix i j k l :: 'd
  show "of_real (real CARD('d) + t) * (\<Sum>m\<in>UNIV. y m $ i * cnj (y m $ k) * (x m $ j * cnj (x m $ l)))
      = of_real CARD('d) * ((if i = k \<and> j = l then 1 else 0) + of_real t * (if i = l \<and> j = k then 1 else 0))"
    using D(5)[of j l i k] by (simp only: mult.commute conj_commute eq_commute)
qed

subsection \<open>Sums of rank-one matrices\<close>

lemma sum_x_x:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0"
  shows "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k)) = (if i = k then of_nat CARD('d) else 0)"
proof -
  let ?d = "real CARD('d)"
  have y: "(\<Sum>j\<in>UNIV. y m $ j * cnj (y m $ j)) = 1" for m
    using normal_decompositionD(2)[OF N, of m] unfolding cinner_def by (simp only: mult.commute)
  have "of_real (?d + t) * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k))
      = of_real (?d + t) * (\<Sum>m\<in>UNIV. \<Sum>j\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ j)))"
    unfolding sum_distrib_left[symmetric] y by simp
  also have "\<dots> = (\<Sum>j\<in>UNIV. of_real (?d + t) * (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k) * (y m $ j * cnj (y m $ j))))"
    by (subst sum.swap) (simp only: sum_distrib_left)
  also have "\<dots> = (\<Sum>j\<in>UNIV. of_real ?d * ((if i = k then 1 else 0) + of_real t * (if j = i then (if i = k then 1 else 0) else 0)))"
    unfolding normal_decompositionD(5)[OF N] by (intro sum.cong refl) auto
  also have "\<dots> = of_real (?d + t) * (if i = k then of_real ?d else 0)"
    unfolding sum_distrib_left[symmetric] sum.distrib by (simp add: algebra_simps)
  finally have "(\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ k)) = (if i = k then of_real ?d else 0)"
    by (rule mult_left_cancel[THEN iffD1, rotated]) (use dt in \<open>simp only: of_real_eq_0_iff\<close>)
  thus ?thesis by simp
qed

lemma sum_option: "(\<Sum>k\<in>UNIV. h k) = h None + (\<Sum>k\<in>UNIV. h (Some k))"
  for h :: "'a::finite option \<Rightarrow> complex"
  by (simp add: UNIV_option_conv sum.reindex)

lemma sum_diag_offdiag:
  "(\<Sum>k\<in>(UNIV :: 'k::finite set). \<Sum>k'\<in>(UNIV :: 'k set). if k = k' then a else b)
     = of_nat CARD('k) * (a + of_nat (CARD('k) - 1) * (b :: complex))"
proof -
  have "(\<Sum>k'\<in>(UNIV :: 'k set). if k = k' then a else b) = a + of_nat (CARD('k) - 1) * b" for k
  proof -
    have "(\<Sum>k'\<in>UNIV. if k = k' then a else b) = a + (\<Sum>k'\<in>UNIV - {k}. b)"
      by (subst sum.remove[of _ k]) (auto intro!: sum.cong)
    thus ?thesis by (simp add: card_Diff_singleton)
  qed
  thus ?thesis by simp
qed

lemma sum_x_y:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0" and tl: "- 1 \<le> t * real CARD('d)"
  shows "(\<Sum>m\<in>UNIV. x m $ i * cnj (y m $ j)) = (if i = j then of_real (real CARD('d) * nu CARD('d) t) else 0)"
proof -
  let ?d = "real CARD('d)" and ?n = "nu (real CARD('d)) t"
  note D = normal_decompositionD[OF N]
  define u :: "('d \<times> 'd) option \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex" where
    "u k p = (case k of None \<Rightarrow> (if fst p = snd p then - of_real (?d * ?n) else 0) | Some m \<Rightarrow> x m $ fst p * cnj (y m $ snd p))" for k p
  have yx: "cinner (x m) (y m) = of_real ?n" for m by (rule normal_decompositionD(3)[OF normal_decomposition_swap[OF N]])
  have ss: "(\<Sum>p\<in>UNIV. u (Some k) p * cnj (u (Some k') p)) = (if k = k' then 1 else of_real (tau ?d t))" for k k'
  proof -
    have "(\<Sum>p\<in>UNIV. u (Some k) p * cnj (u (Some k') p)) = cinner (x k') (x k) * cinner (y k) (y k')"
      unfolding cinner_def sum_product sum_pair u_def by (simp add: mult_ac)
    thus ?thesis using D(1,2) D(4)[of k' k] by (cases "k = k'") auto
  qed
  have ns: "(\<Sum>p\<in>UNIV. u None p * cnj (u (Some k) p)) = - of_real (?d * ?n\<^sup>2)" for k
  proof -
    have "(\<Sum>p\<in>UNIV. u None p * cnj (u (Some k) p)) = - of_real (?d * ?n) * cinner (x k) (y k)"
      unfolding cinner_def sum_distrib_left sum_pair u_def by (simp add: mult_ac if_distrib if_distribR cong: if_cong)
    thus ?thesis unfolding yx by (simp add: power2_eq_square)
  qed
  have sn: "(\<Sum>p\<in>UNIV. u (Some k) p * cnj (u None p)) = - of_real (?d * ?n\<^sup>2)" for k
    using arg_cong[OF ns[of k], of cnj] by (simp add: mult.commute)
  have nn: "(\<Sum>p\<in>UNIV. u None p * cnj (u None p)) = of_real (?d * (?d * ?n)\<^sup>2)"
    unfolding sum_pair u_def by (simp add: if_distrib if_distribR power2_eq_square cong: if_cong)
  have n2: "?n\<^sup>2 = (1 + t * ?d) / (?d + t)" unfolding nu_def using dt tl by simp
  have "?d * (?d * ?n)\<^sup>2 - ?d\<^sup>2 * (?d * ?n\<^sup>2) - ?d\<^sup>2 * (?d * ?n\<^sup>2) + ?d\<^sup>2 * (1 + (?d\<^sup>2 - 1) * tau ?d t) = 0"
    unfolding power_mult_distrib n2 tau_def using dt by (simp add: field_simps power2_eq_square)
  note z0 = arg_cong[OF this, of complex_of_real]
  have z: "of_real (?d * (?d * ?n)\<^sup>2) - of_real (?d\<^sup>2) * of_real (?d * ?n\<^sup>2) - of_real (?d\<^sup>2) * of_real (?d * ?n\<^sup>2)
      + of_real (?d\<^sup>2) * (1 + of_real (?d\<^sup>2 - 1) * of_real (tau ?d t)) = (0 :: complex)"
    using z0 by (simp only: of_real_0 of_real_1 of_real_add of_real_diff of_real_mult of_real_power)
  have cn: "(of_nat CARD('d \<times> 'd) :: complex) = of_real (?d\<^sup>2)" by (simp add: power2_eq_square)
  have cn1: "(of_nat (CARD('d \<times> 'd) - 1) :: complex) = of_real (?d\<^sup>2 - 1)"
    by (simp add: power2_eq_square of_nat_diff Suc_leI)
  have "(\<Sum>k\<in>UNIV. u k (i, j) * cnj ((\<lambda>_ _. 1) k ())) = 0"
  proof (rule tensor_sum_zero)
    show "(\<Sum>k\<in>UNIV. \<Sum>k'\<in>UNIV. (\<Sum>a\<in>UNIV. u k a * cnj (u k' a)) * (\<Sum>b\<in>(UNIV :: unit set). cnj 1 * 1)) = 0"
      unfolding sum_option ss ns sn nn sum.distrib using z
      by (simp add: sum_diag_offdiag[unfolded cn cn1] cn sum_negf) (simp add: algebra_simps power2_eq_square power4_eq_xxxx)
  qed
  thus ?thesis unfolding sum_option u_def by (auto simp: add_eq_0_iff)
qed

subsection \<open>Sums of tensors\<close>

definition wedge :: "complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> complex" where
  "wedge u v p q = u $ p * v $ q - v $ p * u $ q"

lemma sum_xy_wedge:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y"
  shows "of_real (real CARD('d) + t) * (\<Sum>m\<in>UNIV. x m $ i * y m $ j * cnj (wedge (x m) (y m) p q))
      = of_real (real CARD('d) * (1 - t)) * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))"
proof -
  have "(\<Sum>m\<in>UNIV. x m $ i * y m $ j * cnj (wedge (x m) (y m) p q))
      = (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ p) * (y m $ j * cnj (y m $ q)))
      - (\<Sum>m\<in>UNIV. x m $ i * cnj (x m $ q) * (y m $ j * cnj (y m $ p)))"
    unfolding wedge_def sum_subtractf[symmetric]
    by (intro sum.cong refl) (simp add: right_diff_distrib mult_ac)
  moreover have key: "D * (A + T * B) - D * (B + T * A) = D * (1 - T) * (A - B)" for A B D T :: complex by algebra
  ultimately show ?thesis
    unfolding of_real_mult of_real_diff of_real_1
    by (simp only: right_diff_distrib[of "complex_of_real (real CARD('d) + t)"] normal_decompositionD(5)[OF N] key)
qed

lemma sum_xx_wedge:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t2: "t\<^sup>2 \<noteq> 1" and dt: "real CARD('d) + t > 0"
    and tl: "- 1 \<le> t * real CARD('d)"
  shows "(\<Sum>m\<in>UNIV. x m $ i * x m $ j * cnj (wedge (x m) (y m) p q)) = 0"
proof -
  let ?d = "real CARD('d)" and ?n = "nu (real CARD('d)) t"
  note D = normal_decompositionD[OF N]
  define \<beta> where "\<beta> = 2 * (1 - t) / (?d + t)"
  have n2: "?n\<^sup>2 = (1 + t * ?d) / (?d + t)" unfolding nu_def using dt tl by simp
  have yx: "cinner (x m) (y m) = of_real ?n" for m by (rule normal_decompositionD(3)[OF normal_decomposition_swap[OF N]])
  have A: "(\<Sum>a\<in>UNIV. (x k $ fst a * x k $ snd a) * cnj (x k' $ fst a * x k' $ snd a)) = cinner (x k') (x k) * cinner (x k') (x k)" for k k'
    unfolding cinner_def sum_product sum_pair fst_conv snd_conv complex_cnj_mult by (simp only: mult_ac)
  have B: "(\<Sum>a\<in>UNIV. cnj (wedge (x k) (y k) (fst a) (snd a)) * wedge (x k') (y k') (fst a) (snd a))
      = 2 * (cinner (x k) (x k') * cinner (y k) (y k') - cinner (x k) (y k') * cinner (y k) (x k'))" for k k'
  proof -
    let ?S = "\<lambda>u v w z. \<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cnj (u $ i) * v $ i) * (cnj (w $ j) * z $ j)"
    have "(\<Sum>a\<in>UNIV. cnj (wedge (x k) (y k) (fst a) (snd a)) * wedge (x k') (y k') (fst a) (snd a))
        = ?S (x k) (x k') (y k) (y k') - ?S (x k) (y k') (y k) (x k') - ?S (y k) (x k') (x k) (y k') + ?S (y k) (y k') (x k) (x k')"
      unfolding sum_pair sum_subtractf[symmetric] sum.distrib[symmetric] fst_conv snd_conv wedge_def complex_cnj_diff complex_cnj_mult
      by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac)
    also have "\<dots> = 2 * (cinner (x k) (x k') * cinner (y k) (y k') - cinner (x k) (y k') * cinner (y k) (x k'))"
      unfolding cinner_def sum_product[symmetric] by (simp add: mult_ac)
    finally show ?thesis .
  qed
  have E: "cinner (x k') (x k) * cinner (x k') (x k)
        * (2 * (cinner (x k) (x k') * cinner (y k) (y k') - cinner (x k) (y k') * cinner (y k) (x k')))
      = (if k = k' then of_real (2 * (1 - ?n\<^sup>2) + \<beta>) else 0) - of_real \<beta> * (cinner (x k') (x k) * cinner (x k) (x k'))" for k k'
  proof (cases "k = k'")
    case True
    thus ?thesis by (simp add: D yx power2_eq_square)
  next
    case False
    let ?a = "cinner (x k) (x k')" and ?b = "cinner (y k) (y k')" and ?cc = "cinner (x k) (y k') * cinner (y k) (x k')"
    have r: "?a * ?b = of_real t * ?cc" by (rule normal_relations(1)[OF N t0 t2 dt False])
    have s: "cinner (x k') (x k) * ?b = of_real (tau ?d t)" using D(4)[of k' k] False by blast
    have "of_real t * (cinner (x k') (x k) * cinner (x k') (x k) * (2 * (?a * ?b - ?cc)))
        = 2 * (of_real t - 1) * (cinner (x k') (x k) * ?a) * (cinner (x k') (x k) * ?b)"
      using r by algebra
    also have "\<dots> = of_real (2 * (t - 1) * tau ?d t) * (cinner (x k') (x k) * ?a)" unfolding s by simp
    also have "2 * (t - 1) * tau ?d t = - (t * \<beta>)" unfolding tau_def \<beta>_def divide_inverse by algebra
    also have "of_real (- (t * \<beta>)) * (cinner (x k') (x k) * ?a)
        = of_real t * (- of_real \<beta> * (cinner (x k') (x k) * ?a))" by simp
    finally have "cinner (x k') (x k) * cinner (x k') (x k) * (2 * (?a * ?b - ?cc)) = - of_real \<beta> * (cinner (x k') (x k) * ?a)"
      by (rule mult_left_cancel[THEN iffD1, rotated]) (use t0 in simp)
    thus ?thesis using False by simp
  qed
  have row: "(\<Sum>k'\<in>UNIV. cinner (x k') (x k) * cinner (x k) (x k')) = of_real ?d" for k
  proof -
    have "(\<Sum>k'\<in>UNIV. cinner (x k') (x k) * cinner (x k) (x k'))
        = (\<Sum>k'\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (x k $ i * cnj (x k $ j)) * (x k' $ j * cnj (x k' $ i)))"
      unfolding cinner_def sum_product by (simp only: mult_ac)
    also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (x k $ i * cnj (x k $ j)) * (\<Sum>k'\<in>UNIV. x k' $ j * cnj (x k' $ i)))"
      unfolding sum_distrib_left by (rule sum_rotate)
    also have "\<dots> = of_real ?d * cinner (x k) (x k)"
      unfolding sum_x_x[OF N dt] cinner_def sum_distrib_left by (simp add: if_distrib mult_ac cong: if_cong)
    finally show ?thesis unfolding D by simp
  qed
  have z: "2 * (1 - ?n\<^sup>2) + \<beta> - \<beta> * ?d = 0"
  proof -
    have "(?d + t) * inverse (?d + t) = 1" using dt by simp
    thus ?thesis unfolding n2 \<beta>_def divide_inverse by algebra
  qed
  define U where "U k a = x k $ fst a * x k $ snd a" for k a
  define L where "L k a = wedge (x k) (y k) (fst a) (snd a)" for k a
  have "(\<Sum>k'\<in>UNIV. (if k = k' then of_real (2 * (1 - ?n\<^sup>2) + \<beta>) else 0) - of_real \<beta> * (cinner (x k') (x k) * cinner (x k) (x k')))
      = complex_of_real (2 * (1 - ?n\<^sup>2) + \<beta> - \<beta> * ?d)" for k
    unfolding sum_subtractf sum_distrib_left[symmetric] row by simp
  hence "(\<Sum>k\<in>UNIV. \<Sum>k'\<in>UNIV. (\<Sum>a\<in>UNIV. U k a * cnj (U k' a)) * (\<Sum>a\<in>UNIV. cnj (L k a) * L k' a)) = 0"
    unfolding U_def L_def A B E z by simp
  hence "(\<Sum>k\<in>UNIV. U k (i, j) * cnj (L k (p, q))) = 0" by (rule tensor_sum_zero)
  thus ?thesis by (simp add: U_def L_def)
qed

end
