theory Invariant_States
  imports Stable_Algebras Noiseless_Form Limit_At_One
begin

section \<open>Channels with an invertible invariant state\<close>

text \<open>If a channel has an invertible invariant state, then $S_k$ is an algebra for all large $k$. The proof uses a limit
$K$ of powers of the channel. The dual map of $K$ sends every matrix into the commutant of the stable system $S$, and this
implies that $S$ contains its double commutant.\<close>

subsection \<open>Maps with at most $d^2$ Kraus operators\<close>

lemma triple_swap: "(\<Sum>y\<in>Y. \<Sum>z\<in>Z. \<Sum>w\<in>W. g w y z) = (\<Sum>w\<in>W. \<Sum>z\<in>Z. \<Sum>y\<in>Y. g w y z)" for g :: "'w \<Rightarrow> 'y \<Rightarrow> 'z \<Rightarrow> 'a::comm_monoid_add"
proof -
  have "(\<Sum>y\<in>Y. \<Sum>z\<in>Z. \<Sum>w\<in>W. g w y z) = (\<Sum>y\<in>Y. \<Sum>w\<in>W. \<Sum>z\<in>Z. g w y z)" by (intro sum.cong refl sum.swap)
  also have "\<dots> = (\<Sum>w\<in>W. \<Sum>y\<in>Y. \<Sum>z\<in>Z. g w y z)" by (rule sum.swap)
  also have "\<dots> = (\<Sum>w\<in>W. \<Sum>z\<in>Z. \<Sum>y\<in>Y. g w y z)" by (intro sum.cong refl sum.swap)
  finally show ?thesis .
qed

lemma kraus_entry: "kraus_map F X $ a $ b = (\<Sum>y\<in>UNIV. \<Sum>z\<in>UNIV. (\<Sum>w\<in>UNIV. F w $ a $ y * cnj (F w $ b $ z)) * X $ y $ z)"
  for F :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof -
  have "kraus_map F X $ a $ b = (\<Sum>w\<in>UNIV. \<Sum>z\<in>UNIV. \<Sum>y\<in>UNIV. F w $ a $ y * cnj (F w $ b $ z) * X $ y $ z)"
    by (simp add: kraus_map_def matrix_matrix_mult_def adj_def sum_distrib_left sum_distrib_right mult_ac)
  also have "\<dots> = (\<Sum>y\<in>UNIV. \<Sum>z\<in>UNIV. \<Sum>w\<in>UNIV. F w $ a $ y * cnj (F w $ b $ z) * X $ y $ z)" by (rule triple_swap[symmetric])
  finally show ?thesis by (simp only: sum_distrib_right)
qed

lemma small_kraus_family:
  fixes F :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  shows "\<exists>K :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. kraus_map K = kraus_map F"
proof -
  define f :: "'k \<Rightarrow> complex ^ ('d \<times> 'd)" where "f w = (\<chi> p. F w $ fst p $ snd p)" for w
  obtain B :: "complex ^ ('d \<times> 'd) ^ ('d \<times> 'd)" where B: "(\<Sum>w\<in>UNIV. outer (f w) (f w)) = adj B ** B"
    using positive_factorization[OF positive_outer_sum[of f UNIV]] by blast
  define K :: "'d \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" where "K p = (\<chi> x y. cnj (B $ p $ (x, y)))" for p
  have "(\<Sum>p\<in>UNIV. K p $ a $ y * cnj (K p $ b $ z)) = (\<Sum>w\<in>UNIV. F w $ a $ y * cnj (F w $ b $ z))" for a b y z
  proof -
    have "(\<Sum>p\<in>UNIV. K p $ a $ y * cnj (K p $ b $ z)) = (adj B ** B) $ (a, y) $ (b, z)" by (simp add: K_def matrix_matrix_mult_def adj_def)
    also have "\<dots> = (\<Sum>w\<in>UNIV. F w $ a $ y * cnj (F w $ b $ z))" unfolding B[symmetric] by (simp add: f_def outer_def)
    finally show ?thesis .
  qed
  hence "kraus_map K X $ a $ b = kraus_map F X $ a $ b" for X a b unfolding kraus_entry by (simp only:)
  hence "kraus_map K X = kraus_map F X" for X by (simp add: vec_eq_iff)
  thus ?thesis by (intro exI[of _ K]) (simp add: fun_eq_iff)
qed

lemma power_kraus_family:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  shows "\<exists>B :: 'd \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd. kraus_map B = kraus_map A ^^ k"
proof (induction k)
  case 0
  have "kraus_map A ^^ 0 = kraus_map (\<lambda>_ :: unit. mat 1 :: complex ^ 'd ^ 'd)" by (simp add: fun_eq_iff kraus_map_def adj_one)
  thus ?case using small_kraus_family[of "\<lambda>_ :: unit. mat 1 :: complex ^ 'd ^ 'd"] by (simp only:)
next
  case (Suc k)
  then obtain B :: "'d \<times> 'd \<Rightarrow> complex ^ 'd ^ 'd" where B: "kraus_map B = kraus_map A ^^ k" by blast
  define F where "F q = A (fst q) ** B (snd q)" for q
  have "kraus_map F X = kraus_map A (kraus_map B X)" for X
    unfolding kraus_map_def sum_over_pairs matrix_sum_mult F_def by (simp add: adj_mult matrix_mul_assoc)
  hence "kraus_map F = kraus_map A ^^ Suc k" by (simp add: fun_eq_iff B)
  thus ?case using small_kraus_family[of F] by metis
qed

subsection \<open>The dual map\<close>

lemma hs_sum_left': "hs (\<Sum>m\<in>M. F m) A = (\<Sum>m\<in>M. hs (F m) A)" for A :: "complex ^ 'd::finite ^ 'd"
  by (induction M rule: infinite_finite_induct) (simp_all add: hs_plus)

lemma hs_dual: "hs (dual_map A Y) X = hs Y (kraus_map A X)" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  by (simp add: dual_map_def kraus_map_def hs_sum_left' hs_sum_right hs_sandwich)

lemma hs_nondegenerate:
  fixes X Y :: "complex ^ 'd::finite ^ 'd"
  assumes "\<And>Z. hs X Z = hs Y Z"
  shows "X = Y"
proof -
  have "cnj (X $ i $ j) = cnj (Y $ i $ j)" for i j using assms[of "outer (axis i 1) (axis j 1)"] hs_commute hs_unit by metis
  thus ?thesis by (simp add: vec_eq_iff)
qed

lemma same_dual_map:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  shows "dual_map A = dual_map B \<longleftrightarrow> kraus_map A = kraus_map B"
proof
  assume "kraus_map A = kraus_map B"
  hence "dual_map A Y = dual_map B Y" for Y by (intro hs_nondegenerate) (simp add: hs_dual)
  thus "dual_map A = dual_map B" by blast
next
  assume d: "dual_map A = dual_map B"
  have "kraus_map A X = kraus_map B X" for X
  proof (rule hs_nondegenerate)
    fix Z
    have "hs Z (kraus_map A X) = hs Z (kraus_map B X)" unfolding hs_dual[symmetric] d ..
    thus "hs (kraus_map A X) Z = hs (kraus_map B X) Z" using hs_commute by metis
  qed
  thus "kraus_map A = kraus_map B" by blast
qed

lemma dual_power:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes B: "kraus_map B = kraus_map A ^^ k"
  shows "dual_map B = dual_map A ^^ k"
proof -
  have "hs ((dual_map A ^^ k) Y) X = hs Y ((kraus_map A ^^ k) X)" for X Y
  proof (induction k arbitrary: Y)
    case (Suc k)
    have "hs ((dual_map A ^^ Suc k) Y) X = hs ((dual_map A ^^ k) (dual_map A Y)) X" by (simp add: funpow_swap1)
    thus ?case unfolding Suc hs_dual by simp
  qed simp
  hence "dual_map B Y = (dual_map A ^^ k) Y" for Y by (intro hs_nondegenerate) (simp add: hs_dual B)
  thus ?thesis by blast
qed

lemma channel_dual: "channel A \<longleftrightarrow> dual_map A (mat 1) = mat 1" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  by (simp add: channel_def dual_map_def)

lemma dual_adj: "dual_map A (adj X) = adj (dual_map A X)" for A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
proof -
  have "adj (\<Sum>i\<in>I. F i) = (\<Sum>i\<in>I. adj (F i))" for F :: "'k \<Rightarrow> complex ^ 'd ^ 'd" and I by (simp add: adj_def vec_eq_iff)
  thus ?thesis by (simp add: dual_map_def adj_mult matrix_mul_assoc)
qed

subsection \<open>The norm of an invariant state\<close>

definition state_form :: "complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> real" where
  "state_form \<rho> Z = Re (hs Z (Z ** \<rho>))"

lemma state_form_properties:
  fixes \<rho> :: "complex ^ 'd::finite ^ 'd"
  assumes p: "positive_matrix \<rho>"
  shows "state_form \<rho> Z \<ge> 0" and "\<rho> ** \<sigma> = mat 1 \<Longrightarrow> state_form \<rho> Z = 0 \<Longrightarrow> Z = 0"
proof -
  obtain B :: "complex ^ 'd ^ 'd" where B: "\<rho> = adj B ** B" using positive_factorization[OF p] by blast
  have f: "hs Z (Z ** \<rho>) = hs (Z ** adj B) (Z ** adj B)"
    using hs_sandwich[of "mat 1" Z "adj B" "Z ** adj B"] unfolding B by (simp add: adj_one matrix_mul_assoc)
  have n: "Re (hs M M) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cmod (M $ i $ j))\<^sup>2)" for M :: "complex ^ 'd ^ 'd"
  proof -
    have "Re (cnj z * z) = (cmod z)\<^sup>2" for z by (simp only: cmod_power2) (simp add: power2_eq_square)
    thus ?thesis by (simp only: hs_def Re_sum)
  qed
  show "state_form \<rho> Z \<ge> 0" unfolding state_form_def f n by (intro sum_nonneg) simp
  assume s: "\<rho> ** \<sigma> = mat 1" "state_form \<rho> Z = 0"
  have "hs (Z ** adj B) (Z ** adj B) = 0" using s(2) hs_diag_real[of "Z ** adj B"] unfolding state_form_def f by simp
  hence "Z ** adj B = 0" by (simp only: hs_self_zero)
  hence "Z ** \<rho> = 0" unfolding B matrix_mul_assoc by simp
  hence "Z ** (\<rho> ** \<sigma>) = 0" unfolding matrix_mul_assoc by simp
  thus "Z = 0" unfolding s(1) by simp
qed

lemma state_form_defect:
  fixes B :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes inv: "kraus_map B \<rho> = \<rho>" and ch: "channel B"
  shows "(\<Sum>i\<in>UNIV. state_form \<rho> (X ** B i - B i ** dual_map B X)) = state_form \<rho> X - state_form \<rho> (dual_map B X)"
proof -
  define T where "T = dual_map B X"
  have h: "hs Z (Z ** \<rho>) = hs (adj Z ** Z) \<rho>" for Z by (simp add: hs_mult_left)
  have "adj (X ** B i - B i ** T) ** (X ** B i - B i ** T) =
    adj (B i) ** (adj X ** X) ** B i - (adj (B i) ** adj X ** B i) ** T - adj T ** (adj (B i) ** X ** B i) + adj T ** (adj (B i) ** B i) ** T" for i
    by (simp add: adj_minus adj_mult mult_diff matrix_mul_assoc)
  hence "(\<Sum>i\<in>UNIV. adj (X ** B i - B i ** T) ** (X ** B i - B i ** T)) =
    dual_map B (adj X ** X) - dual_map B (adj X) ** T - adj T ** dual_map B X + adj T ** (\<Sum>i\<in>UNIV. adj (B i) ** B i) ** T"
    unfolding dual_map_def matrix_sum_mult by (simp only: sum_subtractf sum.distrib)
  also have "\<dots> = dual_map B (adj X ** X) - adj T ** T" using ch unfolding dual_adj channel_def T_def[symmetric] by simp
  finally have s: "(\<Sum>i\<in>UNIV. adj (X ** B i - B i ** T) ** (X ** B i - B i ** T)) = dual_map B (adj X ** X) - adj T ** T" .
  have "(\<Sum>i\<in>UNIV. hs (X ** B i - B i ** T) ((X ** B i - B i ** T) ** \<rho>)) = hs (dual_map B (adj X ** X) - adj T ** T) \<rho>"
    unfolding h hs_sum_left'[symmetric] s ..
  also have "\<dots> = hs (dual_map B (adj X ** X)) \<rho> - hs (adj T ** T) \<rho>" by (simp add: hs_def sum_subtractf left_diff_distrib)
  also have "\<dots> = hs X (X ** \<rho>) - hs T (T ** \<rho>)" unfolding hs_dual inv h ..
  finally show ?thesis unfolding state_form_def T_def[symmetric] by (simp flip: Re_sum)
qed

subsection \<open>Limits\<close>

lemma matrix_limits:
  fixes F G :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "F \<longlonglongrightarrow> A" "G \<longlonglongrightarrow> B"
  shows "(\<lambda>n. F n ** G n) \<longlonglongrightarrow> A ** B" "(\<lambda>n. adj (F n)) \<longlonglongrightarrow> adj A"
proof -
  have e: "(\<lambda>n. F n $ i $ j) \<longlonglongrightarrow> A $ i $ j" "(\<lambda>n. G n $ i $ j) \<longlonglongrightarrow> B $ i $ j" for i j
    by (rule tendsto_vec_nth[OF tendsto_vec_nth[OF assms(1)]], rule tendsto_vec_nth[OF tendsto_vec_nth[OF assms(2)]])
  have m: "(\<lambda>n. \<Sum>k\<in>UNIV. F n $ i $ k * G n $ k $ j) \<longlonglongrightarrow> (\<Sum>k\<in>UNIV. A $ i $ k * B $ k $ j)" for i j
    by (rule tendsto_sum) (rule tendsto_mult[OF e])
  show "(\<lambda>n. F n ** G n) \<longlonglongrightarrow> A ** B" unfolding matrix_matrix_mult_def by (rule tendsto_vec_lambda, rule tendsto_vec_lambda, rule m)
  show "(\<lambda>n. adj (F n)) \<longlonglongrightarrow> adj A" unfolding adj_def by (rule tendsto_vec_lambda, rule tendsto_vec_lambda, rule tendsto_cnj, rule e)
qed

lemma dual_map_limit:
  fixes K :: "nat \<Rightarrow> 'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "\<And>p. (\<lambda>n. K n p) \<longlonglongrightarrow> L p"
  shows "(\<lambda>n. dual_map (K n) X) \<longlonglongrightarrow> dual_map L X"
  unfolding dual_map_def by (intro tendsto_sum matrix_limits(1) matrix_limits(2)[OF _ tendsto_const] assms tendsto_const)

lemma dual_map_continuous:
  fixes K :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "Z \<longlonglongrightarrow> W"
  shows "(\<lambda>n. dual_map K (Z n)) \<longlonglongrightarrow> dual_map K W"
  unfolding dual_map_def by (rule tendsto_sum) (rule matrix_limits(1)[OF matrix_limits(1)[OF tendsto_const assms] tendsto_const])

lemma limit_in_subspace:
  fixes X :: "nat \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes S: "mspace.subspace S" and X: "\<And>n. X n \<in> S" "X \<longlonglongrightarrow> L"
  shows "L \<in> S"
proof -
  have "c *\<^sub>R x = mscale (of_real c) x" for c and x :: "complex ^ 'd ^ 'd" by (simp add: vec_eq_iff scaleR_conv_of_real[of _ "_ :: complex"])
  hence "subspace S" using mspace.subspace_0[OF S] mspace.subspace_add[OF S] mspace.subspace_scale[OF S] by (simp add: subspace_def)
  thus ?thesis using closed_sequentially[OF closed_subspace] X by blast
qed

lemma channel_bounded:
  fixes K :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes "channel K"
  shows "norm (K p) \<le> (\<Sum>i\<in>(UNIV :: 'd set). \<Sum>j\<in>(UNIV :: 'd set). 1)"
proof -
  have "cmod (K p $ i $ j) \<le> 1" for i j
  proof -
    have "(\<Sum>q\<in>UNIV. \<Sum>l\<in>UNIV. cnj (K q $ l $ j) * K q $ l $ j) = (\<Sum>q\<in>UNIV. adj (K q) ** K q) $ j $ j" by (simp add: matrix_matrix_mult_def adj_def)
    also have "\<dots> = 1" using assms by (simp add: channel_def mat_def)
    finally have o: "(\<Sum>q\<in>UNIV. \<Sum>l\<in>UNIV. cnj (K q $ l $ j) * K q $ l $ j) = 1" .
    have "cnj z * z = of_real ((cmod z)\<^sup>2)" for z unfolding complex_norm_square by (rule mult.commute)
    from o[unfolded this] have "complex_of_real (\<Sum>q\<in>UNIV. \<Sum>l\<in>UNIV. (cmod (K q $ l $ j))\<^sup>2) = 1" by (simp only: of_real_sum)
    hence s: "(\<Sum>q\<in>UNIV. \<Sum>l\<in>UNIV. (cmod (K q $ l $ j))\<^sup>2) = 1" using of_real_eq_1_iff by blast
    have "(cmod (K p $ i $ j))\<^sup>2 \<le> (\<Sum>l\<in>UNIV. (cmod (K p $ l $ j))\<^sup>2)" by (rule member_le_sum) simp_all
    also have "\<dots> \<le> (\<Sum>q\<in>UNIV. \<Sum>l\<in>UNIV. (cmod (K q $ l $ j))\<^sup>2)" by (rule member_le_sum) (simp_all add: sum_nonneg)
    finally show ?thesis unfolding s by (simp add: power2_le_imp_le[of _ 1])
  qed
  moreover have "norm (K p) \<le> (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cmod (K p $ i $ j))"
  proof -
    have "norm (K p) \<le> (\<Sum>i\<in>UNIV. norm (K p $ i))" unfolding norm_vec_def[of "K p"] by (rule L2_set_le_sum) simp
    also have "\<dots> \<le> (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cmod (K p $ i $ j))"
      by (intro sum_mono, subst norm_vec_def, rule L2_set_le_sum) simp
    finally show ?thesis .
  qed
  ultimately show ?thesis by (meson order_trans sum_mono)
qed

end
