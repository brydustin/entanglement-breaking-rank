theory Stable_Systems
  imports Invariant_States
begin

section \<open>The stable system of a channel with an invertible invariant state is an algebra\<close>

lemma powers_become_constant:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A"
  shows "\<exists>k. \<forall>j\<ge>k. power_system A j = power_system A k"
proof -
  have "\<exists>k. power_system A k = power_system A (Suc k)"
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    have "k \<le> mspace.dim (power_system A k)" for k
    proof (induction k)
      case (Suc k)
      have le: "mspace.dim (power_system A k) \<le> mspace.dim (power_system A (Suc k))" by (rule mspace.dim_subset[OF power_system_Suc[OF ch]])
      have "mspace.dim (power_system A k) \<noteq> mspace.dim (power_system A (Suc k))"
      proof
        assume "mspace.dim (power_system A k) = mspace.dim (power_system A (Suc k))"
        hence "power_system A k = power_system A (Suc k)"
          by (intro mspace.subspace_dim_equal[OF subspace_power_system subspace_power_system power_system_Suc[OF ch]]) simp
        thus False using n by blast
      qed
      thus ?case using Suc le by linarith
    qed simp
    from this[of "Suc (CARD('d) * CARD('d))"] show False
      using mspace.dim_subset[of "power_system A (Suc (CARD('d) * CARD('d)))" UNIV] dim_matrices[where 'm = 'd and 'n = 'd] by simp
  qed
  then obtain k where "power_system A k = power_system A (Suc k)" by blast
  from power_system_constant[OF this] show ?thesis by (metis le_add_diff_inverse)
qed

text \<open>A limit $K$ of powers, and the limit $W'$ of the dual powers applied to $X$.\<close>

lemma limit_of_powers:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and \<rho>: "positive_matrix \<rho>" "\<rho> ** \<sigma> = mat 1" "kraus_map A \<rho> = \<rho>"
    and k: "\<And>j. k \<le> j \<Longrightarrow> power_system A j = power_system A k"
  shows "\<exists>K :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. channel K \<and> (\<forall>p q. adj (K p) ** K q \<in> power_system A k) \<and>
    (\<forall>X. dual_map K X \<in> commutant (power_system A k))"
proof -
  let ?T = "dual_map A"
  obtain B :: "nat \<Rightarrow> 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" where B: "\<And>n. kraus_map (B n) = kraus_map A ^^ n" using power_kraus_family[where A = A] by metis
  have D: "dual_map (B n) = ?T ^^ n" for n by (rule dual_power[OF B])
  have "(?T ^^ n) (mat 1) = mat 1" for n using ch by (induction n) (simp_all add: channel_dual)
  hence chB: "channel (B n)" for n by (simp add: channel_dual D)
  define C where "C = (\<Sum>i\<in>(UNIV :: 'd set). \<Sum>j\<in>(UNIV :: 'd set). 1 :: real)"
  have bd: "norm (B n p) \<le> C" for n p unfolding C_def by (rule channel_bounded[OF chB])
  obtain r K0 K where r: "strict_mono r" "\<And>p. (\<lambda>n. B (r n) p) \<longlonglongrightarrow> K0 p" "\<And>p. (\<lambda>n. B (r n + k) p) \<longlonglongrightarrow> K p"
    using convergent_subsequences[of B C "\<lambda>n. B (n + k)", OF bd bd] by blast
  have invB: "kraus_map (B n) \<rho> = \<rho>" for n unfolding B by (induction n) (simp_all add: \<rho>(3))
  let ?q = "state_form \<rho>"
  note q0 = state_form_properties(1)[OF \<rho>(1)] and q1 = state_form_properties(2)[OF \<rho>(1,2)]
  have lim0: "(\<lambda>n. (?T ^^ r n) X) \<longlonglongrightarrow> dual_map K0 X" for X using dual_map_limit[of "\<lambda>n. B (r n)" K0 X, OF r(2)] unfolding D .
  have lim1: "(\<lambda>n. (?T ^^ (r n + k)) X) \<longlonglongrightarrow> dual_map K X" for X using dual_map_limit[of "\<lambda>n. B (r n + k)" K X, OF r(3)] unfolding D .
  have KK: "dual_map K X = dual_map (B k) (dual_map K0 X)" for X
  proof (rule LIMSEQ_unique[OF lim1])
    have "(\<lambda>n. dual_map (B k) ((?T ^^ r n) X)) \<longlonglongrightarrow> dual_map (B k) (dual_map K0 X)"
      by (rule dual_map_continuous[OF lim0])
    moreover have "dual_map (B k) ((?T ^^ r n) X) = (?T ^^ (r n + k)) X" for n unfolding D by (simp add: funpow_add add.commute[of _ k])
    ultimately show "(\<lambda>n. (?T ^^ (r n + k)) X) \<longlonglongrightarrow> dual_map (B k) (dual_map K0 X)" by (simp only:)
  qed
  have q_lim: "(\<lambda>n. ?q (Z n)) \<longlonglongrightarrow> ?q W" if "Z \<longlonglongrightarrow> W" for Z W
  proof -
    have m: "(\<lambda>n. Z n ** \<rho>) \<longlonglongrightarrow> W ** \<rho>" by (rule matrix_limits(1)[OF that tendsto_const])
    have e: "(\<lambda>n. cnj (Z n $ i $ j) * (Z n ** \<rho>) $ i $ j) \<longlonglongrightarrow> cnj (W $ i $ j) * (W ** \<rho>) $ i $ j" for i j
      by (rule tendsto_mult[OF tendsto_cnj[OF tendsto_vec_nth[OF tendsto_vec_nth[OF that]]] tendsto_vec_nth[OF tendsto_vec_nth[OF m]]])
    show ?thesis unfolding state_form_def hs_def by (rule tendsto_Re, rule tendsto_sum, rule tendsto_sum, rule e)
  qed
  have same: "?q (dual_map K X) = ?q (dual_map K0 X)" for X
  proof -
    let ?a = "\<lambda>n. ?q ((?T ^^ n) X)"
    have "?a (Suc n) \<le> ?a n" for n
    proof -
      have "0 \<le> ?q ((?T ^^ n) X) - ?q (dual_map A ((?T ^^ n) X))"
        unfolding state_form_defect[OF \<rho>(3) ch, symmetric] by (intro sum_nonneg q0)
      thus ?thesis by simp
    qed
    hence "decseq ?a" by (rule decseq_SucI)
    then obtain l where l: "?a \<longlonglongrightarrow> l" using decseq_convergent[of ?a 0] q0 by blast
    have "strict_mono (\<lambda>n. r n + k)" using r(1) by (simp add: strict_mono_def)
    from LIMSEQ_subseq_LIMSEQ[OF l this] LIMSEQ_subseq_LIMSEQ[OF l r(1)]
    have "(\<lambda>n. ?a (r n + k)) \<longlonglongrightarrow> l" "(\<lambda>n. ?a (r n)) \<longlonglongrightarrow> l" by (simp_all add: o_def)
    thus ?thesis using LIMSEQ_unique[OF q_lim[OF lim1]] LIMSEQ_unique[OF q_lim[OF lim0]] by metis
  qed
  have inter: "dual_map K0 X ** B k i = B k i ** dual_map K X" for X i
  proof -
    let ?Z = "\<lambda>i. dual_map K0 X ** B k i - B k i ** dual_map (B k) (dual_map K0 X)"
    have "(\<Sum>i\<in>UNIV. ?q (?Z i)) = 0" unfolding state_form_defect[OF invB chB] unfolding KK[symmetric] same by simp
    hence "\<forall>i\<in>UNIV. ?q (?Z i) = 0" using sum_nonneg_eq_0_iff[of UNIV "\<lambda>i. ?q (?Z i)", OF finite q0] by blast
    hence "?q (?Z i) = 0" by blast
    hence "?Z i = 0" by (rule q1)
    thus ?thesis unfolding KK[symmetric] by simp
  qed
  have comm: "dual_map K X \<in> commutant (power_system A k)" for X
  proof -
    have i2: "adj (B k i) ** dual_map K0 X = dual_map K X ** adj (B k i)" for i
      using arg_cong[OF inter[of "adj X" i], of adj] unfolding dual_adj by (simp add: adj_mult)
    have "products (B k) p \<in> commutant {dual_map K X}" for p
    proof -
      have "products (B k) p ** dual_map K X = (adj (B k (fst p)) ** dual_map K0 X) ** B k (snd p)"
        unfolding products_def by (simp only: matrix_mul_assoc[symmetric] inter)
      also have "\<dots> = dual_map K X ** products (B k) p" unfolding i2 products_def by (simp only: matrix_mul_assoc)
      finally show ?thesis by (simp add: commutant_def)
    qed
    hence "operator_system (B k) \<subseteq> commutant {dual_map K X}" unfolding operator_system_def
      using commutant_algebra[of "{dual_map K X}"] by (intro mspace.span_minimal) (auto simp: matrix_algebra_def)
    hence "power_system A k \<subseteq> commutant {dual_map K X}" unfolding operator_system_power[OF B] .
    thus ?thesis by (auto simp: commutant_def)
  qed
  have "channel K" unfolding channel_dual
  proof (rule LIMSEQ_unique[OF lim1])
    have "(?T ^^ (r n + k)) (mat 1) = mat 1" for n using chB[of "r n + k"] unfolding channel_dual D .
    thus "(\<lambda>n. (?T ^^ (r n + k)) (mat 1)) \<longlonglongrightarrow> mat 1" by simp
  qed
  moreover have "adj (K p) ** K q \<in> power_system A k" for p q
  proof (rule limit_in_subspace[OF subspace_power_system])
    show "(\<lambda>n. adj (B (r n + k) p) ** B (r n + k) q) \<longlonglongrightarrow> adj (K p) ** K q" by (rule matrix_limits(1)[OF matrix_limits(2)[OF r(3) tendsto_const] r(3)])
    fix n
    have "products (B (r n + k)) (p, q) \<in> operator_system (B (r n + k))" unfolding operator_system_def by (rule mspace.span_base) (rule rangeI)
    thus "adj (B (r n + k) p) ** B (r n + k) q \<in> power_system A k"
      unfolding operator_system_power[OF B] k[of "r n + k", simplified] products_def by simp
  qed
  ultimately show ?thesis using comm by blast
qed

lemma contains_double_commutant:
  fixes K :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel K" and S: "mspace.subspace S" "star_closed S" and p: "\<And>p q. adj (K p) ** K q \<in> S"
    and c: "\<And>X. dual_map K X \<in> commutant S"
  shows "commutant (commutant S) \<subseteq> S"
proof
  let ?A = "commutant (commutant S)"
  have alg: "matrix_algebra ?A" "star_closed ?A" using commutant_algebra commutant_star[OF commutant_star[OF S(2)]] by auto
  fix x assume x: "x \<in> ?A"
  obtain b where b: "b > 0" "\<And>v. norm (x *v v) \<le> b * norm v"
    using linear_bounded_pos[OF matrix_vector_mul_linear[of x]] by (metis mult.commute)
  define t where "t = complex_of_real (1 / b)"
  define y where "y = mscale t x"
  have sA: "mspace.subspace ?A" and mA: "\<And>X Y. X \<in> ?A \<Longrightarrow> Y \<in> ?A \<Longrightarrow> X ** Y \<in> ?A" and oA: "mat 1 \<in> ?A" using alg(1) by (auto simp: matrix_algebra_def)
  have y: "y \<in> ?A" unfolding y_def by (rule mspace.subspace_scale[OF sA x])
  have y': "adj y \<in> ?A" using y alg(2) by (simp add: star_closed_def)
  define M where "M = mat 1 - adj y ** y"
  have MA: "M \<in> ?A" unfolding M_def by (intro mspace.subspace_diff[OF sA] oA mA y y')
  have "positive_matrix M" unfolding positive_matrix_def
  proof (intro conjI allI)
    show "adj M = M" unfolding M_def by (simp add: adj_minus adj_mult adj_one)
    fix v
    have "norm (y *v v) \<le> norm v"
    proof -
      have "norm (y *v v) = norm ((1 / b) *\<^sub>R (x *v v))" unfolding y_def t_def by (simp add: mscale_vector vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"] norm_vec_def L2_set_def norm_mult power_mult_distrib norm_divide)
      also have "\<dots> = (1 / b) * norm (x *v v)" using b(1) by simp
      also have "\<dots> \<le> (1 / b) * (b * norm v)" using b(1) by (intro mult_left_mono b(2)) simp
      finally show ?thesis using b(1) by simp
    qed
    hence n: "(norm (y *v v))\<^sup>2 \<le> (norm v)\<^sup>2" by (rule power_mono) simp
    have "M *v v = v - (adj y ** y) *v v" unfolding M_def by (simp add: matrix_vector_mult_diff_rdistrib)
    moreover have "cinner v (v - w) = cinner v v - cinner v w" for w by (simp add: cinner_def right_diff_distrib sum_subtractf)
    ultimately have "cinner v (M *v v) = cinner v v - cinner v ((adj y ** y) *v v)" by (simp only:)
    also have "\<dots> = of_real ((norm v)\<^sup>2) - of_real ((norm (y *v v))\<^sup>2)"
      using cinner_through_product[of v "\<lambda>_ :: unit. y" "()" "()" v] by (simp only: cinner_self_norm)
    finally show "Re (cinner v (M *v v)) \<ge> 0" using n by simp
  qed
  then obtain R where R: "R \<in> ?A" "positive_matrix R" "R ** R = M" using positive_square_root[OF alg(1) MA] by blast
  have Rh: "adj R = R" using R(2) by (simp add: positive_matrix_def)
  define G where "G q = K (fst q) ** (if snd q then y else R)" for q :: "'k \<times> bool"
  have "dual_map G X = dual_map K X" for X
  proof -
    let ?W = "dual_map K X"
    have cW: "a ** ?W = ?W ** a" if "a \<in> ?A" for a using c[of X] that by (auto simp: commutant_def)
    have "dual_map G X = (\<Sum>b\<in>UNIV. adj (if b then y else R) ** ?W ** (if b then y else R))"
      unfolding dual_map_def sum_over_pairs matrix_sum_mult by (subst sum.swap) (simp add: G_def adj_mult matrix_mul_assoc)
    also have "\<dots> = adj y ** ?W ** y + R ** ?W ** R" by (simp add: UNIV_bool Rh add.commute)
    also have "\<dots> = ?W ** (adj y ** y + R ** R)" unfolding cW[OF y'] cW[OF R(1)] mult_add by (simp only: matrix_mul_assoc)
    also have "\<dots> = ?W" unfolding R(3) M_def by simp
    finally show ?thesis .
  qed
  hence "dual_map G = dual_map K" by blast
  hence "kraus_map G = kraus_map K" by (simp only: same_dual_map)
  hence "(\<Sum>q\<in>UNIV. G q ** X ** adj (G q)) = (\<Sum>p\<in>UNIV. K p ** X ** adj (K p))" for X unfolding kraus_map_def by metis
  hence sp: "mspace.span (range G) = mspace.span (range K)" by (intro same_map_same_span) simp_all
  have K_y: "adj (K p) ** (K p ** y) \<in> S" for p
  proof -
    have "G (p, True) \<in> mspace.span (range K)" unfolding sp[symmetric] by (rule mspace.span_base) (rule rangeI)
    hence "K p ** y \<in> mspace.span (range K)" by (simp add: G_def)
    moreover have "mspace.span (range K) \<subseteq> {Z. adj (K p) ** Z \<in> S}"
    proof (rule mspace.span_minimal)
      show "range K \<subseteq> {Z. adj (K p) ** Z \<in> S}" using assms(4) by auto
      show "mspace.subspace {Z. adj (K p) ** Z \<in> S}"
        using mspace.subspace_0[OF S(1)] mspace.subspace_add[OF S(1)] mspace.subspace_scale[OF S(1)] by (intro mspace.subspaceI) (simp_all add: mult_add mult_mscale)
    qed
    ultimately show ?thesis by blast
  qed
  have "y = (\<Sum>p\<in>UNIV. adj (K p) ** K p) ** y" using ch by (simp add: channel_def)
  also have "\<dots> = (\<Sum>p\<in>UNIV. adj (K p) ** (K p ** y))" unfolding matrix_sum_mult by (simp only: matrix_mul_assoc)
  also have "\<dots> \<in> S" by (intro mspace.subspace_sum[OF S(1)] K_y)
  finally have "mscale (of_real b) y \<in> S" by (rule mspace.subspace_scale[OF S(1)])
  moreover have "mscale (of_real b) y = x" using b(1) by (simp add: y_def t_def vec_eq_iff)
  ultimately show "x \<in> S" by simp
qed

theorem stable_system_is_algebra:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and \<rho>: "positive_matrix \<rho>" "invertible \<rho>" "kraus_map A \<rho> = \<rho>"
  shows "\<exists>k. \<forall>j\<ge>k. power_system A j = generated_algebra (power_system A j)"
proof -
  obtain k where k: "\<And>j. k \<le> j \<Longrightarrow> power_system A j = power_system A k" using powers_become_constant[OF ch] by blast
  obtain \<sigma> where \<sigma>: "\<rho> ** \<sigma> = mat 1" using \<rho>(2) by (auto simp: invertible_def)
  have sc: "star_closed (power_system A k)" using power_system_adj by (auto simp: star_closed_def)
  obtain K :: "'d \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" where K: "channel K" "\<And>p q. adj (K p) ** K q \<in> power_system A k" "\<And>X. dual_map K X \<in> commutant (power_system A k)"
    using limit_of_powers[OF ch \<rho>(1) \<sigma> \<rho>(3) k] by blast
  have "generated_algebra (power_system A k) \<subseteq> power_system A k"
    unfolding generated_algebra_eq[OF sc] by (rule contains_double_commutant[OF K(1) subspace_power_system sc K(2,3)])
  hence "power_system A k = generated_algebra (power_system A k)" using generated_algebra_algebra(3) by blast
  hence "power_system A j = generated_algebra (power_system A j)" if "k \<le> j" for j unfolding k[OF that] .
  thus ?thesis by blast
qed

corollary eventual_agreement:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes A: "channel A" "positive_matrix \<rho>" "invertible \<rho>" "kraus_map A \<rho> = \<rho>"
    and B: "channel B" "positive_matrix \<tau>" "invertible \<tau>" "kraus_map B \<tau> = \<tau>"
    and e: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> 2 * CARD('d) - 2 \<Longrightarrow> power_system A k = power_system B k"
  shows "\<exists>k. \<forall>j\<ge>k. power_system A j = power_system B j"
proof -
  obtain k l where k: "\<And>j. k \<le> j \<Longrightarrow> power_system A j = generated_algebra (power_system A j)" and l: "\<And>j. l \<le> j \<Longrightarrow> power_system B j = generated_algebra (power_system B j)"
    using stable_system_is_algebra[OF A] stable_system_is_algebra[OF B] by blast
  have "power_system A j = power_system B j" if "max k l \<le> j" for j
    using k[of j] l[of j] generated_algebras_agree[OF A(1) B(1) e] that by simp
  thus ?thesis by blast
qed

end
