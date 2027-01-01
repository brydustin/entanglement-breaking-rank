theory Equal_Distances
  imports Product_Limits
begin

section \<open>Products of two vanishing families with the same product\<close>

text \<open>Let $a^{ip}_{jl}b^{ip}_{jl}=T$ with $a,b\to0$, and suppose that at every scale the limits of $a$ and $b$ are multiples of
numbers $m^{ip}_{jl}=|w^{ip}_j-w^{ip}_l|=|v^{jl}_i-v^{jl}_p|$, where the $w$ and the $v$ have modulus one and sum zero.
Then all $m^{ip}_{jl}$ with $i\ne p$ and $j\ne l$ are equal.\<close>

definition distance_table :: "('d::finite \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> bool" where
  "distance_table m \<longleftrightarrow>
     (\<forall>i p. i \<noteq> p \<longrightarrow> (\<exists>w :: 'd \<Rightarrow> complex. (\<forall>j. cmod (w j) = 1) \<and> (\<Sum>j\<in>UNIV. w j) = 0 \<and> (\<forall>j l. m i p j l = cmod (w j - w l)))) \<and>
     (\<forall>j l. j \<noteq> l \<longrightarrow> (\<exists>v :: 'd \<Rightarrow> complex. (\<forall>i. cmod (v i) = 1) \<and> (\<Sum>i\<in>UNIV. v i) = 0 \<and> (\<forall>i p. m i p j l = cmod (v i - v p))))"

lemma distance_tableD:
  assumes "distance_table m" "i \<noteq> p"
  obtains w :: "'d::finite \<Rightarrow> complex" where "\<And>j. cmod (w j) = 1" "(\<Sum>j\<in>UNIV. w j) = 0" "\<And>j l. m i p j l = cmod (w j - w l)"
  using assms unfolding distance_table_def by blast

lemma distance_table_swap: "distance_table m \<Longrightarrow> distance_table (\<lambda>j l i p. m i p j l)"
  unfolding distance_table_def by blast

lemma not_constant:
  fixes w :: "'d::finite \<Rightarrow> complex"
  assumes w: "\<And>j. cmod (w j) = 1" and s: "(\<Sum>j\<in>UNIV. w j) = 0"
  shows "\<exists>l. w l \<noteq> w j"
proof (rule ccontr)
  assume "\<not> ?thesis"
  hence "(\<Sum>l\<in>UNIV. w l) = (\<Sum>l\<in>(UNIV :: 'd set). w j)" by (intro sum.cong) auto
  hence "(\<Sum>l\<in>UNIV. w l) = of_nat CARD('d) * w j" by simp
  thus False using s w[of j] by auto
qed

lemma sum_square_distances:
  fixes w :: "'d::finite \<Rightarrow> complex"
  assumes w: "\<And>j. cmod (w j) = 1" and s: "(\<Sum>j\<in>UNIV. w j) = 0"
  shows "(\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. (cmod (w j - w l))\<^sup>2) = 2 * (real CARD('d))\<^sup>2"
proof -
  have "(cmod (w j - w l))\<^sup>2 = 2 - 2 * Re (cnj (w j) * w l)" for j l
  proof -
    have "(cmod (w j - w l))\<^sup>2 = (cmod (w j))\<^sup>2 + (cmod (w l))\<^sup>2 - 2 * Re (cnj (w j) * w l)"
      unfolding cmod_power2 by (simp add: power2_eq_square algebra_simps)
    thus ?thesis unfolding w by simp
  qed
  hence "(\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. (cmod (w j - w l))\<^sup>2) = (\<Sum>j\<in>(UNIV :: 'd set). \<Sum>l\<in>(UNIV :: 'd set). 2) - 2 * (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. Re (cnj (w j) * w l))"
    by (simp add: sum_subtractf sum_distrib_left)
  also have "(\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. Re (cnj (w j) * w l)) = (\<Sum>j\<in>UNIV. Re (cnj (w j) * (\<Sum>l\<in>UNIV. w l)))"
    by (simp only: sum_distrib_left Re_sum)
  also have "\<dots> = 0" unfolding s by simp
  finally show ?thesis by (simp add: power2_eq_square)
qed

lemma four_points:
  fixes w :: "'d::finite \<Rightarrow> complex"
  assumes w: "\<And>j. cmod (w j) = 1" and c: "\<And>j l. j \<noteq> l \<Longrightarrow> cmod (w j - w l) = c" "0 < c" and d: "4 \<le> CARD('d)"
  shows False
proof -
  obtain A :: "'d set" where A: "card A = 4" using obtain_subset_with_card_n[OF d] by blast
  then obtain a b p q where q: "A = {a, b, p, q}" "distinct [a, b, p, q]" by (auto simp: eval_nat_numeral card_Suc_eq)
  define z where "z j = cnj (w a) * w j" for j
  have chord: "(cmod (w a - w j))\<^sup>2 = 2 - 2 * Re (z j)" for j
  proof -
    have "(cmod (w a - w j))\<^sup>2 = (cmod (w a))\<^sup>2 + (cmod (w j))\<^sup>2 - 2 * Re (z j)"
      unfolding cmod_power2 z_def by (simp add: power2_eq_square algebra_simps)
    thus ?thesis unfolding w by simp
  qed
  have re: "Re (z j) = 1 - c\<^sup>2 / 2" if "j \<noteq> a" for j
  proof -
    have "c\<^sup>2 = 2 - 2 * Re (z j)" using chord[of j] unfolding c(1)[OF that[symmetric]] .
    thus ?thesis by linarith
  qed
  have "(Re (z j))\<^sup>2 + (Im (z j))\<^sup>2 = 1" for j
    using w[of a] w[of j] unfolding cmod_power2[symmetric] z_def by (simp add: norm_mult)
  hence im: "(Im (z j))\<^sup>2 = 1 - (1 - c\<^sup>2 / 2)\<^sup>2" if "j \<noteq> a" for j using re[OF that] by (metis add_diff_cancel_left')
  have "Im (z b) = Im (z p) \<or> Im (z b) = Im (z q) \<or> Im (z p) = Im (z q)"
  proof -
    have "(Im (z b))\<^sup>2 = (Im (z p))\<^sup>2" "(Im (z b))\<^sup>2 = (Im (z q))\<^sup>2" using im[of b] im[of p] im[of q] q(2) by auto
    thus ?thesis unfolding power2_eq_iff by linarith
  qed
  moreover have "z i \<noteq> z j" if "i \<noteq> j" for i j
  proof
    assume "z i = z j"
    hence "cnj (w a) * (w i - w j) = 0" unfolding z_def by (simp add: algebra_simps)
    hence "w i = w j" using w[of a] by auto
    thus False using c(1)[OF that] c(2) by simp
  qed
  ultimately show False using re[of b] re[of p] re[of q] q(2) by (auto simp: complex_eq_iff)
qed

lemma two_elements: "2 \<le> CARD('d::finite) \<Longrightarrow> \<exists>u v :: 'd. u \<noteq> v"
proof (rule ccontr)
  assume d: "2 \<le> CARD('d)" and "\<not> ?thesis"
  hence "(UNIV :: 'd set) \<subseteq> {undefined}" by blast
  from card_mono[OF _ this] show False using d by simp
qed

lemma joint_subsequence:
  fixes F :: "nat \<Rightarrow> 'k::finite \<Rightarrow> real"
  assumes "\<And>n k. 0 \<le> F n k" "\<And>n k. F n k \<le> 1"
  obtains r L where "strict_mono r" "\<And>k. (\<lambda>n. F (r n) k) \<longlonglongrightarrow> L k"
proof -
  have "norm (F n k) \<le> 1" for n k using assms[of n k] by simp
  from convergent_subsequences[of F 1 F, OF this this] show ?thesis using that by blast
qed

lemma constant_subsequence:
  fixes c :: "nat \<Rightarrow> 'k::finite"
  shows "\<exists>r k. strict_mono (r :: nat \<Rightarrow> nat) \<and> (\<forall>n. c (r n) = k)"
proof -
  have "\<exists>k\<in>range c. infinite (c -` {k})" using inf_img_fin_dom'[of c UNIV] by auto
  then obtain k where k: "infinite {n. c n = k}" by (auto simp: vimage_def)
  have "strict_mono (enumerate {n. c n = k})" by (simp add: strict_mono_def enumerate_mono k)
  moreover have "c (enumerate {n. c n = k} n) = k" for n using enumerate_in_set[OF k, of n] by simp
  ultimately show ?thesis by blast
qed

text \<open>The number $a^{ip}_{jl}$ is only used for $i\ne p$ and $j\ne l$. Limits at a scale $s$ are multiples of $m$.\<close>

definition rigid_family :: "(nat \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> bool" where
  "rigid_family a T m \<longleftrightarrow> (\<forall>r s i p L. strict_mono r \<longrightarrow> i \<noteq> p \<longrightarrow> (\<forall>n. 0 < s n) \<longrightarrow> (\<forall>n j l. j \<noteq> l \<longrightarrow> a (r n) i p j l \<le> s n) \<longrightarrow>
     (\<lambda>n. T (r n) / s n) \<longlonglongrightarrow> 0 \<longrightarrow>
     (\<forall>q j k l. q \<noteq> i \<longrightarrow> q \<noteq> p \<longrightarrow> j \<noteq> k \<longrightarrow> k \<noteq> l \<longrightarrow> (\<lambda>n. a (r n) i q j k * a (r n) q p k l / s n) \<longlonglongrightarrow> 0) \<longrightarrow>
     (\<forall>j l. j \<noteq> l \<longrightarrow> (\<lambda>n. a (r n) i p j l / s n) \<longlonglongrightarrow> L j l) \<longrightarrow>
     (\<exists>\<rho>\<ge>0. \<forall>j l. j \<noteq> l \<longrightarrow> L j l = \<rho> * m i p j l))"

lemma rigid_familyD:
  assumes "rigid_family a T m" "strict_mono r" "i \<noteq> p" "\<And>n. 0 < s n" "\<And>n j l. j \<noteq> l \<Longrightarrow> a (r n) i p j l \<le> s n" "(\<lambda>n. T (r n) / s n) \<longlonglongrightarrow> 0"
    "\<And>q j k l. q \<noteq> i \<Longrightarrow> q \<noteq> p \<Longrightarrow> j \<noteq> k \<Longrightarrow> k \<noteq> l \<Longrightarrow> (\<lambda>n. a (r n) i q j k * a (r n) q p k l / s n) \<longlonglongrightarrow> 0"
    "\<And>j l. j \<noteq> l \<Longrightarrow> (\<lambda>n. a (r n) i p j l / s n) \<longlonglongrightarrow> L j l"
  shows "\<exists>\<rho>\<ge>0. \<forall>j l. j \<noteq> l \<longrightarrow> L j l = \<rho> * m i p j l"
  using assms(1)[unfolded rigid_family_def, rule_format, of r i p s L] assms(2-) by blast

definition off_diagonal :: "('d \<times> 'd \<times> 'd \<times> 'd) set" where
  "off_diagonal = {(i, p, j, l). i \<noteq> p \<and> j \<noteq> l}"

text \<open>The limits at the largest scale.\<close>

lemma largest_scale:
  fixes a :: "nat \<Rightarrow> 'd::finite \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real"
  assumes d: "2 \<le> CARD('d)" and pos: "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> 0 < a n i p j l" and lim: "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<lambda>n. a n i p j l) \<longlonglongrightarrow> 0"
  obtains A r L where "\<And>n. 0 < A n" "A \<longlonglongrightarrow> 0" "strict_mono (r :: nat \<Rightarrow> nat)" "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> a n i p j l \<le> A n"
    "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<lambda>n. a (r n) i p j l / A (r n)) \<longlonglongrightarrow> L i p j l" "\<exists>i p j l. i \<noteq> p \<and> j \<noteq> l \<and> L i p j l \<noteq> 0"
proof -
  define A where "A n = (\<Sum>(i, p, j, l)\<in>off_diagonal. a n i p j l)" for n
  obtain u v :: 'd where uv: "u \<noteq> v" using two_elements[OF d] by blast
  have ne: "(u, v, u, v) \<in> off_diagonal" using uv by (simp add: off_diagonal_def)
  have le: "a n i p j l \<le> A n" if "i \<noteq> p" "j \<noteq> l" for n i p j l
  proof -
    have "(case (i, p, j, l) of (i, p, j, l) \<Rightarrow> a n i p j l) \<le> A n" unfolding A_def
      by (rule member_le_sum) (use that pos[of _ _ _ _ n] in \<open>auto simp: off_diagonal_def less_imp_le\<close>)
    thus ?thesis by simp
  qed
  have A0: "0 < A n" for n using le[OF uv uv, of n] pos[OF uv uv, of n] by linarith
  have AL: "A \<longlonglongrightarrow> 0"
  proof -
    have "(\<lambda>n. \<Sum>x\<in>off_diagonal. (case x of (i, p, j, l) \<Rightarrow> a n i p j l)) \<longlonglongrightarrow> (\<Sum>x\<in>(off_diagonal :: ('d \<times> 'd \<times> 'd \<times> 'd) set). 0)"
      by (rule tendsto_sum) (use lim in \<open>auto simp: off_diagonal_def\<close>)
    thus ?thesis unfolding A_def by simp
  qed
  define F where "F n x = (if x \<in> off_diagonal then (case x of (i, p, j, l) \<Rightarrow> a n i p j l / A n) else 0)" for n and x :: "'d \<times> 'd \<times> 'd \<times> 'd"
  have "0 \<le> F n x" "F n x \<le> 1" for n x
    using le[of _ _ _ _ n] pos[of _ _ _ _ n] A0[of n] by (auto simp: F_def off_diagonal_def less_imp_le)
  then obtain r G where r: "strict_mono r" and G: "\<And>x. (\<lambda>n. F (r n) x) \<longlonglongrightarrow> G x" using joint_subsequence[of F] by blast
  have sumF: "(\<Sum>x\<in>off_diagonal. F n x) = 1" for n
  proof -
    have "(\<Sum>x\<in>off_diagonal. F n x) = (\<Sum>x\<in>off_diagonal. (case x of (i, p, j, l) \<Rightarrow> a n i p j l) / A n)"
      by (intro sum.cong) (auto simp: F_def)
    also have "\<dots> = A n / A n" unfolding A_def sum_divide_distrib ..
    finally show ?thesis using A0[of n] by simp
  qed
  have "(\<lambda>n. \<Sum>x\<in>off_diagonal. F (r n) x) \<longlonglongrightarrow> (\<Sum>x\<in>off_diagonal. G x)" by (intro tendsto_sum G)
  hence "(\<Sum>x\<in>off_diagonal. G x) = 1" unfolding sumF by (simp add: LIMSEQ_const_iff)
  then obtain x where x: "x \<in> off_diagonal" "G x \<noteq> 0" by (metis (no_types, lifting) sum.neutral zero_neq_one)
  show ?thesis
  proof (rule that[of A r "\<lambda>i p j l. G (i, p, j, l)"])
    show "(\<lambda>n. a (r n) i p j l / A (r n)) \<longlonglongrightarrow> G (i, p, j, l)" if "i \<noteq> p" "j \<noteq> l" for i p j l
      using G[of "(i, p, j, l)"] that by (simp add: F_def off_diagonal_def)
    show "\<exists>i p j l. i \<noteq> p \<and> j \<noteq> l \<and> G (i, p, j, l) \<noteq> 0" using x unfolding off_diagonal_def by blast
  qed (use A0 AL r le in blast)+
qed

lemma bounded_product_limit:
  fixes x y s :: "nat \<Rightarrow> real"
  assumes "\<And>n. 0 \<le> x n" "\<And>n. x n \<le> s n" "\<And>n. 0 \<le> y n" "\<And>n. 0 < s n" and y: "y \<longlonglongrightarrow> 0"
  shows "(\<lambda>n. x n * y n / s n) \<longlonglongrightarrow> 0"
proof (rule tendsto_sandwich[OF _ _ tendsto_const y])
  show "eventually (\<lambda>n. 0 \<le> x n * y n / s n) sequentially" using assms(1,3,4) by (simp add: less_imp_le)
  have "x n * y n / s n \<le> y n" for n
  proof -
    have "x n * y n \<le> s n * y n" using assms(2,3) by (intro mult_right_mono) simp_all
    thus ?thesis using assms(4)[of n] by (simp add: divide_le_eq mult.commute)
  qed
  thus "eventually (\<lambda>n. x n * y n / s n \<le> y n) sequentially" by simp
qed

lemma uniform_scale:
  assumes R: "rigid_family a T m" and pos: "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> 0 < a n i p j l" and lim: "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<lambda>n. a (r n) i p j l) \<longlonglongrightarrow> 0"
    and r: "strict_mono r" and A: "\<And>n. 0 < A n" "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> a (r n) i p j l \<le> A n" and T: "(\<lambda>n. T (r n) / A n) \<longlonglongrightarrow> 0"
    and L: "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<lambda>n. a (r n) i p j l / A n) \<longlonglongrightarrow> L i p j l"
  shows "\<exists>\<rho>. \<forall>i p j l. i \<noteq> p \<longrightarrow> j \<noteq> l \<longrightarrow> 0 \<le> \<rho> i p \<and> L i p j l = \<rho> i p * m i p j l"
proof -
  have "\<exists>\<rho>\<ge>0. \<forall>j l. j \<noteq> l \<longrightarrow> L i p j l = \<rho> * m i p j l" if ip: "i \<noteq> p" for i p
  proof (rule rigid_familyD[OF R r ip A(1) _ T])
    show "a (r n) i p j l \<le> A n" if "j \<noteq> l" for n j l by (rule A(2)[OF ip that])
    show "(\<lambda>n. a (r n) i q j k * a (r n) q p k l / A n) \<longlonglongrightarrow> 0" if h: "q \<noteq> i" "q \<noteq> p" "j \<noteq> k" "k \<noteq> l" for q j k l
      by (rule bounded_product_limit[OF _ _ _ A(1) lim[OF h(2,4)]]) (use h A(2) pos in \<open>auto intro: less_imp_le\<close>)
    show "(\<lambda>n. a (r n) i p j l / A n) \<longlonglongrightarrow> L i p j l" if "j \<noteq> l" for j l by (rule L[OF ip that])
  qed
  hence "\<forall>i p. \<exists>\<rho>. i \<noteq> p \<longrightarrow> 0 \<le> \<rho> \<and> (\<forall>j l. j \<noteq> l \<longrightarrow> L i p j l = \<rho> * m i p j l)" by blast
  then obtain \<rho> where "\<And>i p. i \<noteq> p \<longrightarrow> 0 \<le> \<rho> i p \<and> (\<forall>j l. j \<noteq> l \<longrightarrow> L i p j l = \<rho> i p * m i p j l)" by metis
  thus ?thesis by blast
qed

lemma subsequence_limit: "f \<longlonglongrightarrow> l \<Longrightarrow> strict_mono r \<Longrightarrow> (\<lambda>n. f (r n)) \<longlonglongrightarrow> l" for f :: "nat \<Rightarrow> 'a::topological_space"
  using LIMSEQ_subseq_LIMSEQ[of f l r] by (simp add: o_def)

lemma constant_weights:
  fixes m :: "'d::finite \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real"
  assumes m: "distance_table m" and e: "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> \<rho> i p * \<sigma> j l * (m i p j l)\<^sup>2 = \<kappa>" and k: "\<kappa> \<noteq> 0" and ip: "i \<noteq> p" "i' \<noteq> p'"
  shows "\<rho> i p = \<rho> i' p'"
proof -
  define c where "c = (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. if j = l then 0 else \<kappa> / \<sigma> j l)"
  have "\<rho> i p * (2 * (real CARD('d))\<^sup>2) = c" if ip: "i \<noteq> p" for i p
  proof -
    obtain w :: "'d \<Rightarrow> complex" where w: "\<And>j. cmod (w j) = 1" "(\<Sum>j\<in>UNIV. w j) = 0" "\<And>j l. m i p j l = cmod (w j - w l)" using distance_tableD[OF m ip] by blast
    have "\<rho> i p * (m i p j l)\<^sup>2 = (if j = l then 0 else \<kappa> / \<sigma> j l)" for j l
    proof (cases "j = l")
      case True thus ?thesis by (simp add: w(3))
    next
      case False
      hence "\<sigma> j l \<noteq> 0" using e[OF ip False] k by auto
      thus ?thesis using e[OF ip False] False by (simp add: field_simps)
    qed
    hence "c = (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. \<rho> i p * (m i p j l)\<^sup>2)" unfolding c_def by simp
    also have "\<dots> = \<rho> i p * (\<Sum>j\<in>UNIV. \<Sum>l\<in>UNIV. (cmod (w j - w l))\<^sup>2)" unfolding w(3) sum_distrib_left ..
    finally show ?thesis unfolding sum_square_distances[OF w(1,2)] by simp
  qed
  from this[OF ip(1)] this[OF ip(2)] have "\<rho> i p * (2 * (real CARD('d))\<^sup>2) = \<rho> i' p' * (2 * (real CARD('d))\<^sup>2)" by simp
  thus ?thesis by simp
qed

lemma no_positive_product:
  fixes m :: "'d::finite \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real"
  assumes d: "4 \<le> CARD('d)" and m: "distance_table m" and e: "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> \<rho> i p * \<sigma> j l * (m i p j l)\<^sup>2 = \<kappa>" and k: "\<kappa> \<noteq> 0"
  shows False
proof -
  have "2 \<le> CARD('d)" using d by simp
  from two_elements[OF this] obtain u v :: 'd where uv: "u \<noteq> v" by blast
  have r: "\<rho> i p = \<rho> u v" if "i \<noteq> p" for i p by (rule constant_weights[where \<rho> = \<rho> and \<sigma> = \<sigma> and \<kappa> = \<kappa>, OF m e k that uv])
  have s: "\<sigma> j l = \<sigma> u v" if "j \<noteq> l" for j l
    by (rule constant_weights[OF distance_table_swap[OF m], of \<sigma> \<rho> \<kappa>]) (use e k that uv in \<open>auto simp: mult_ac\<close>)
  obtain w :: "'d \<Rightarrow> complex" where w: "\<And>j. cmod (w j) = 1" "(\<Sum>j\<in>UNIV. w j) = 0" "\<And>j l. m u v j l = cmod (w j - w l)" using distance_tableD[OF m uv] by blast
  have q: "\<rho> u v * \<sigma> u v * (cmod (w j - w l))\<^sup>2 = \<kappa>" if "j \<noteq> l" for j l using e[OF uv that] s[OF that] unfolding w(3) by simp
  have n: "\<rho> u v * \<sigma> u v \<noteq> 0" using q[OF uv] k by auto
  have "cmod (w j - w l) = cmod (w u - w v)" if "j \<noteq> l" for j l
  proof -
    have "(cmod (w j - w l))\<^sup>2 = (cmod (w u - w v))\<^sup>2" using q[OF that] q[OF uv] n by (metis mult_left_cancel)
    thus ?thesis by simp
  qed
  moreover have "0 < cmod (w u - w v)" using q[OF uv] k by auto
  ultimately show False using four_points[of w "cmod (w u - w v)", OF w(1) _ _ d] by blast
qed

theorem no_rigid_product:
  fixes a b :: "nat \<Rightarrow> 'd::finite \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> real"
  assumes d: "4 \<le> CARD('d)" and m: "distance_table m"
    and a: "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> 0 < a n i p j l" "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<lambda>n. a n i p j l) \<longlonglongrightarrow> 0" "rigid_family a T m"
    and b: "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> 0 < b n i p j l" "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<lambda>n. b n i p j l) \<longlonglongrightarrow> 0" "rigid_family (\<lambda>n j l i p. b n i p j l) T (\<lambda>j l i p. m i p j l)"
    and ab: "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> a n i p j l * b n i p j l = T n"
  shows False
proof -
  have d2: "2 \<le> CARD('d)" using d by simp
  from two_elements[OF this] obtain u v :: 'd where uv: "u \<noteq> v" by blast
  obtain A r1 \<alpha> where A: "\<And>n. 0 < A n" "A \<longlonglongrightarrow> 0" "strict_mono r1" "\<And>n i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> a n i p j l \<le> A n"
      "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<lambda>n. a (r1 n) i p j l / A (r1 n)) \<longlonglongrightarrow> \<alpha> i p j l" "\<exists>i p j l. i \<noteq> p \<and> j \<noteq> l \<and> \<alpha> i p j l \<noteq> 0"
    by (rule largest_scale[where a = a, OF d2 a(1,2)], assumption+) (rule that; assumption)
  define b' where "b' n j l i p = b (r1 n) i p j l" for n j l i p
  have b'1: "0 < b' n j l i p" if "j \<noteq> l" "i \<noteq> p" for n j l i p unfolding b'_def by (rule b(1)[OF that(2,1)])
  have b'2: "(\<lambda>n. b' n j l i p) \<longlonglongrightarrow> 0" if "j \<noteq> l" "i \<noteq> p" for j l i p unfolding b'_def by (rule subsequence_limit[OF b(2)[OF that(2,1)] A(3)])
  obtain B r2 \<beta> where B: "\<And>n. 0 < B n" "B \<longlonglongrightarrow> 0" "strict_mono r2" "\<And>n j l i p. j \<noteq> l \<Longrightarrow> i \<noteq> p \<Longrightarrow> b' n j l i p \<le> B n"
      "\<And>j l i p. j \<noteq> l \<Longrightarrow> i \<noteq> p \<Longrightarrow> (\<lambda>n. b' (r2 n) j l i p / B (r2 n)) \<longlonglongrightarrow> \<beta> j l i p" "\<exists>j l i p. j \<noteq> l \<and> i \<noteq> p \<and> \<beta> j l i p \<noteq> 0"
    by (rule largest_scale[where a = b', OF d2 b'1 b'2], assumption+) (rule that; assumption)
  define r where "r n = r1 (r2 n)" for n
  have r: "strict_mono r" unfolding r_def using A(3) B(3) by (simp add: strict_mono_def)
  define As where "As n = A (r n)" for n
  define Bs where "Bs n = B (r2 n)" for n
  have As: "0 < As n" and Bs: "0 < Bs n" for n unfolding As_def Bs_def by (rule A(1), rule B(1))
  have aA: "a (r n) i p j l \<le> As n" and bB: "b (r n) i p j l \<le> Bs n" if "i \<noteq> p" "j \<noteq> l" for n i p j l
    using A(4)[OF that, of "r n"] B(4)[OF that(2,1), of "r2 n"] unfolding As_def Bs_def b'_def r_def by simp_all
  have al: "(\<lambda>n. a (r n) i p j l / As n) \<longlonglongrightarrow> \<alpha> i p j l" and bl: "(\<lambda>n. b (r n) i p j l / Bs n) \<longlonglongrightarrow> \<beta> j l i p" if "i \<noteq> p" "j \<noteq> l" for i p j l
    using subsequence_limit[OF A(5)[OF that] B(3)] B(5)[OF that(2,1)] unfolding As_def Bs_def r_def b'_def by simp_all
  have a0: "(\<lambda>n. a (r n) i p j l) \<longlonglongrightarrow> 0" and b0: "(\<lambda>n. b (r n) i p j l) \<longlonglongrightarrow> 0" if "i \<noteq> p" "j \<noteq> l" for i p j l
    using subsequence_limit[OF a(2)[OF that] r] subsequence_limit[OF b(2)[OF that] r] .
  have TA: "(\<lambda>n. T (r n) / As n) \<longlonglongrightarrow> 0"
    unfolding ab[OF uv uv, symmetric] by (rule bounded_product_limit[OF _ aA[OF uv uv] _ As b0[OF uv uv]]) (use a(1) b(1) uv in \<open>auto intro: less_imp_le\<close>)
  have TB: "(\<lambda>n. T (r n) / Bs n) \<longlonglongrightarrow> 0"
    unfolding ab[OF uv uv, symmetric] mult.commute[of "a _ _ _ _ _"] by (rule bounded_product_limit[OF _ bB[OF uv uv] _ Bs a0[OF uv uv]]) (use a(1) b(1) uv in \<open>auto intro: less_imp_le\<close>)
  obtain \<rho> where \<rho>: "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> 0 \<le> \<rho> i p" "\<And>i p j l. i \<noteq> p \<Longrightarrow> j \<noteq> l \<Longrightarrow> \<alpha> i p j l = \<rho> i p * m i p j l"
  proof -
    have "\<exists>\<rho>. \<forall>i p j l. i \<noteq> p \<longrightarrow> j \<noteq> l \<longrightarrow> 0 \<le> \<rho> i p \<and> \<alpha> i p j l = \<rho> i p * m i p j l"
    proof (rule uniform_scale[where a = a and L = \<alpha> and r = r and A = As, OF a(3)])
      show "0 < a n i p j l" if "i \<noteq> p" "j \<noteq> l" for n i p j l by (rule a(1)[OF that])
      show "(\<lambda>n. a (r n) i p j l) \<longlonglongrightarrow> 0" if "i \<noteq> p" "j \<noteq> l" for i p j l by (rule a0[OF that])
      show "a (r n) i p j l \<le> As n" if "i \<noteq> p" "j \<noteq> l" for n i p j l by (rule aA[OF that])
      show "(\<lambda>n. a (r n) i p j l / As n) \<longlonglongrightarrow> \<alpha> i p j l" if "i \<noteq> p" "j \<noteq> l" for i p j l by (rule al[OF that])
    qed (rule r As TA)+
    thus thesis using that by blast
  qed
  have "\<exists>\<sigma>. \<forall>j l i p. j \<noteq> l \<longrightarrow> i \<noteq> p \<longrightarrow> 0 \<le> \<sigma> j l \<and> \<beta> j l i p = \<sigma> j l * m i p j l"
  proof (rule uniform_scale[where a = "\<lambda>n j l i p. b n i p j l" and L = \<beta> and r = r and A = Bs, OF b(3)])
    show "0 < b n i p j l" if "j \<noteq> l" "i \<noteq> p" for n i p j l by (rule b(1)[OF that(2,1)])
    show "(\<lambda>n. b (r n) i p j l) \<longlonglongrightarrow> 0" if "j \<noteq> l" "i \<noteq> p" for i p j l by (rule b0[OF that(2,1)])
    show "b (r n) i p j l \<le> Bs n" if "j \<noteq> l" "i \<noteq> p" for n i p j l by (rule bB[OF that(2,1)])
    show "(\<lambda>n. b (r n) i p j l / Bs n) \<longlonglongrightarrow> \<beta> j l i p" if "j \<noteq> l" "i \<noteq> p" for i p j l by (rule bl[OF that(2,1)])
  qed (rule r Bs TB)+
  then obtain \<sigma> where \<sigma>: "\<And>j l i p. j \<noteq> l \<Longrightarrow> i \<noteq> p \<Longrightarrow> 0 \<le> \<sigma> j l" "\<And>j l i p. j \<noteq> l \<Longrightarrow> i \<noteq> p \<Longrightarrow> \<beta> j l i p = \<sigma> j l * m i p j l" by blast
  have prodl: "(\<lambda>n. T (r n) / (As n * Bs n)) \<longlonglongrightarrow> \<alpha> i p j l * \<beta> j l i p" if "i \<noteq> p" "j \<noteq> l" for i p j l
  proof -
    have "a (r n) i p j l / As n * (b (r n) i p j l / Bs n) = T (r n) / (As n * Bs n)" for n by (simp add: ab[OF that, symmetric])
    thus ?thesis using tendsto_mult[OF al[OF that] bl[OF that]] by (simp add: ab[OF that])
  qed
  define \<kappa> where "\<kappa> = \<alpha> u v u v * \<beta> u v u v"
  have \<kappa>: "\<rho> i p * \<sigma> j l * (m i p j l)\<^sup>2 = \<kappa>" if "i \<noteq> p" "j \<noteq> l" for i p j l
    using LIMSEQ_unique[OF prodl[OF that] prodl[OF uv uv]] \<rho>(2)[OF that] \<sigma>(2)[OF that(2,1)] unfolding \<kappa>_def by (simp add: power2_eq_square mult_ac)
  have \<kappa>0: "\<kappa> = 0" using no_positive_product[OF d m \<kappa>] by blast
  define Good where "Good = {(i, p). i \<noteq> p \<and> (\<exists>j l. j \<noteq> l \<and> \<sigma> j l \<noteq> 0 \<and> m i p j l \<noteq> 0)}"
  obtain j1 l1 i1 p1 where Q: "j1 \<noteq> l1" "i1 \<noteq> p1" "\<beta> j1 l1 i1 p1 \<noteq> 0" using B(6) by blast
  have g1: "(i1, p1) \<in> Good" using Q \<sigma>(2)[OF Q(1,2)] unfolding Good_def by auto
  have split: "(i, q) \<in> Good \<or> (q, p) \<in> Good" if g: "(i, p) \<in> Good" and q: "q \<noteq> i" "q \<noteq> p" for i p q
  proof -
    obtain j l where jl: "j \<noteq> l" "\<sigma> j l \<noteq> 0" "m i p j l \<noteq> 0" using g unfolding Good_def by blast
    obtain w :: "'d \<Rightarrow> complex" where w: "\<And>i p. m i p j l = cmod (w i - w p)" by (rule distance_tableD[OF distance_table_swap[OF m] jl(1)]) (rule that; assumption)
    have "w i \<noteq> w p" using jl(3) unfolding w by simp
    hence "w i \<noteq> w q \<or> w q \<noteq> w p" by metis
    hence "m i q j l \<noteq> 0 \<or> m q p j l \<noteq> 0" unfolding w by simp
    thus ?thesis using jl q unfolding Good_def by blast
  qed
  define M where "M n x = (\<Sum>(j, l)\<in>{(j, l). j \<noteq> l}. a (r n) (fst x) (snd x) j l)" for n and x :: "'d \<times> 'd"
  have aM: "a (r n) i p j l \<le> M n (i, p)" if "i \<noteq> p" "j \<noteq> l" for n i p j l
  proof -
    have "(case (j, l) of (j, l) \<Rightarrow> a (r n) i p j l) \<le> M n (i, p)" unfolding M_def fst_conv snd_conv
      by (rule member_le_sum) (use that a(1) in \<open>auto intro: less_imp_le\<close>)
    thus ?thesis by simp
  qed
  have "\<exists>x\<in>Good. \<forall>y\<in>Good. M n y \<le> M n x" for n
  proof -
    have "Max (M n ` Good) \<in> M n ` Good" using g1 by (intro Max_in) auto
    then obtain x where x: "x \<in> Good" "Max (M n ` Good) = M n x" by blast
    have "M n y \<le> Max (M n ` Good)" if "y \<in> Good" for y using that by (intro Max_ge) auto
    hence "\<forall>y\<in>Good. M n y \<le> M n x" unfolding x(2) by blast
    thus ?thesis using x(1) by blast
  qed
  hence "\<forall>n. \<exists>x. x \<in> Good \<and> (\<forall>y\<in>Good. M n y \<le> M n x)" by blast
  from choice[OF this] obtain c where c: "\<And>n. c n \<in> Good" "\<And>n y. y \<in> Good \<Longrightarrow> M n y \<le> M n (c n)" by blast
  obtain r3 :: "nat \<Rightarrow> nat" and ip where r3: "strict_mono r3" "\<And>n. c (r3 n) = ip" using constant_subsequence[of c] by blast
  obtain i p where ip: "ip = (i, p)" by (cases ip)
  have gip: "(i, p) \<in> Good" using c(1)[of "r3 0"] unfolding r3(2) ip .
  hence i_p: "i \<noteq> p" unfolding Good_def by blast
  define s where "s n = M (r3 n) (i, p)" for n
  have s: "0 < s n" for n using aM[OF i_p uv, of "r3 n"] a(1)[OF i_p uv, of "r (r3 n)"] unfolding s_def by linarith
  define F where "F n x = (if fst x \<noteq> snd x then a (r (r3 n)) i p (fst x) (snd x) / s n else 0)" for n and x :: "'d \<times> 'd"
  have "0 \<le> F n x" "F n x \<le> 1" for n x
    using aM[OF i_p, of "fst x" "snd x" "r3 n"] a(1)[OF i_p, of "fst x" "snd x" "r (r3 n)"] s[of n] unfolding F_def s_def by (auto simp: less_imp_le)
  then obtain r4 G where r4: "strict_mono r4" and G: "\<And>x. (\<lambda>n. F (r4 n) x) \<longlonglongrightarrow> G x" using joint_subsequence[of F] by blast
  define R where "R n = r3 (r4 n)" for n
  have R: "strict_mono R" unfolding R_def using r3(1) r4 by (simp add: strict_mono_def)
  have rR: "strict_mono (\<lambda>n. r (R n))" using r R by (simp add: strict_mono_def)
  have Gl: "(\<lambda>n. a (r (R n)) i p j l / s (r4 n)) \<longlonglongrightarrow> G (j, l)" if "j \<noteq> l" for j l using G[of "(j, l)"] that unfolding F_def R_def by simp
  have bR: "(\<lambda>n. b (r (R n)) i p j l) \<longlonglongrightarrow> 0" and aR: "(\<lambda>n. a (r (R n)) i p j l) \<longlonglongrightarrow> 0" if "i \<noteq> p" "j \<noteq> l" for i p j l
    using subsequence_limit[OF b0[OF that] R] subsequence_limit[OF a0[OF that] R] .
  have bound: "a (r (R n)) i p j l \<le> s (r4 n)" if "j \<noteq> l" for n j l using aM[OF i_p that, of "R n"] unfolding s_def R_def .
  have good_bound: "a (r (R n)) i' p' j l \<le> s (r4 n)" if g: "(i', p') \<in> Good" and jl: "j \<noteq> l" for n i' p' j l
  proof -
    have "a (r (R n)) i' p' j l \<le> M (R n) (i', p')" by (rule aM) (use g jl in \<open>auto simp: Good_def\<close>)
    also have "\<dots> \<le> M (R n) (c (R n))" by (rule c(2)[OF g])
    also have "c (R n) = (i, p)" unfolding R_def r3(2) ip ..
    finally show ?thesis unfolding s_def R_def .
  qed
  have "\<exists>\<rho>'\<ge>0. \<forall>j l. j \<noteq> l \<longrightarrow> G (j, l) = \<rho>' * m i p j l"
  proof (rule rigid_familyD[OF a(3) rR i_p s bound _ _ Gl])
    show "(\<lambda>n. T (r (R n)) / s (r4 n)) \<longlonglongrightarrow> 0" unfolding ab[OF i_p uv, symmetric]
      by (rule bounded_product_limit[OF _ bound[OF uv] _ s bR[OF i_p uv]]) (use a(1) b(1) uv i_p in \<open>auto intro: less_imp_le\<close>)
    fix q j k l :: 'd assume q: "q \<noteq> i" "q \<noteq> p" and jk: "j \<noteq> k" and kl: "k \<noteq> l"
    from split[OF gip q] show "(\<lambda>n. a (r (R n)) i q j k * a (r (R n)) q p k l / s (r4 n)) \<longlonglongrightarrow> 0"
    proof
      assume g: "(i, q) \<in> Good"
      show ?thesis by (rule bounded_product_limit[OF _ good_bound[OF g jk] _ s aR[OF q(2) kl]]) (use a(1) q jk kl in \<open>auto intro: less_imp_le\<close>)
    next
      assume g: "(q, p) \<in> Good"
      have "(\<lambda>n. a (r (R n)) q p k l * a (r (R n)) i q j k / s (r4 n)) \<longlonglongrightarrow> 0"
        by (rule bounded_product_limit[OF _ good_bound[OF g kl] _ s aR[OF q(1)[symmetric] jk]]) (use a(1) q jk kl in \<open>auto intro: less_imp_le\<close>)
      thus ?thesis by (simp only: mult.commute)
    qed
  qed
  then obtain \<rho>' where \<rho>': "\<And>j l. j \<noteq> l \<Longrightarrow> G (j, l) = \<rho>' * m i p j l" by blast
  have "\<rho>' \<noteq> 0"
  proof
    assume z: "\<rho>' = 0"
    have "(\<Sum>x\<in>{(j, l). j \<noteq> l}. F n x) = (\<Sum>x\<in>{(j, l). j \<noteq> l}. (case x of (j, l) \<Rightarrow> a (r (r3 n)) i p j l) / s n)" for n by (intro sum.cong) (auto simp: F_def)
    also have "\<dots> n = s n / s n" for n unfolding s_def M_def sum_divide_distrib by simp
    finally have "(\<Sum>x\<in>{(j, l). j \<noteq> l}. F n x) = 1" for n using s[of n] by simp
    moreover have "(\<lambda>n. \<Sum>x\<in>{(j, l). j \<noteq> l}. F (r4 n) x) \<longlonglongrightarrow> (\<Sum>x\<in>{(j, l). j \<noteq> l}. G x)" by (intro tendsto_sum G)
    ultimately have "(\<Sum>x\<in>{(j, l). j \<noteq> l}. G x) = 1" by (simp add: LIMSEQ_const_iff)
    moreover have "(\<Sum>x\<in>{(j, l). j \<noteq> l}. G x) = 0" using \<rho>' z by (intro sum.neutral) auto
    ultimately show False by simp
  qed
  have second: "(\<lambda>n. T (r (R n)) / (s (r4 n) * Bs (R n))) \<longlonglongrightarrow> G (j, l) * \<beta> j l i p" if "j \<noteq> l" for j l
  proof -
    have "a (r (R n)) i p j l / s (r4 n) * (b (r (R n)) i p j l / Bs (R n)) = T (r (R n)) / (s (r4 n) * Bs (R n))" for n by (simp add: ab[OF i_p that, symmetric])
    thus ?thesis using tendsto_mult[OF Gl[OF that] subsequence_limit[OF bl[OF i_p that] R]] by (simp add: ab[OF i_p that])
  qed
  obtain j0 l0 where jl0: "j0 \<noteq> l0" "\<sigma> j0 l0 \<noteq> 0" "m i p j0 l0 \<noteq> 0" using gip unfolding Good_def by blast
  have spread: "\<sigma> j l \<noteq> 0" if jl: "j \<noteq> l" "m i p j l \<noteq> 0" for j l
  proof -
    have "G (j, l) * \<beta> j l i p = G (j0, l0) * \<beta> j0 l0 i p" by (rule LIMSEQ_unique[OF second[OF jl(1)] second[OF jl0(1)]])
    also have "\<dots> \<noteq> 0" using \<rho>'[OF jl0(1)] \<sigma>(2)[OF jl0(1) i_p] jl0 \<open>\<rho>' \<noteq> 0\<close> by simp
    finally show ?thesis using \<sigma>(2)[OF jl(1) i_p] by auto
  qed
  obtain i0 p0 where ip0: "i0 \<noteq> p0" "\<rho> i0 p0 \<noteq> 0" using A(6) \<rho>(2) by (metis mult_zero_left)
  obtain w :: "'d \<Rightarrow> complex" where w: "\<And>j. cmod (w j) = 1" "(\<Sum>j\<in>UNIV. w j) = 0" "\<And>j l. m i p j l = cmod (w j - w l)" using distance_tableD[OF m i_p] by blast
  obtain w0 :: "'d \<Rightarrow> complex" where w0: "\<And>j. cmod (w0 j) = 1" "(\<Sum>j\<in>UNIV. w0 j) = 0" "\<And>j l. m i0 p0 j l = cmod (w0 j - w0 l)" using distance_tableD[OF m ip0(1)] by blast
  have same: "w0 j = w0 l" if "w j \<noteq> w l" for j l
  proof -
    have jl: "j \<noteq> l" "m i p j l \<noteq> 0" using that by (auto simp: w(3))
    have "\<rho> i0 p0 * \<sigma> j l * (m i0 p0 j l)\<^sup>2 = 0" using \<kappa>[OF ip0(1) jl(1)] \<kappa>0 by simp
    thus ?thesis using ip0(2) spread[OF jl] by (simp add: w0(3))
  qed
  have "w0 l = w0 j" for j l
  proof (cases "w j = w l")
    case True
    obtain k where "w k \<noteq> w j" using not_constant[OF w(1,2)] by blast
    thus ?thesis using same[of j k] same[of l k] True by simp
  next
    case False thus ?thesis using same[of j l] by simp
  qed
  thus False using not_constant[OF w0(1,2)] by blast
qed

end
