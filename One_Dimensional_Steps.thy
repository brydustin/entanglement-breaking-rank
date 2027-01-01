theory One_Dimensional_Steps
  imports Central_Steps Dimension_Four_Powers
begin

section \<open>Steps of dimension one that add no central element\<close>

text \<open>A channel for which $\dim S_k=2d+k$ for $1\le k\le d-2$, and every $S_k$ with $k\ge1$ generates $M_d$.  The matrices in
$S_k$ are diagonal outside of the last row and the last column, and their diagonal entries at the places $1,\dots,d-1-k$ are equal.\<close>

lemma in_subspace_if_units:
  fixes X :: "complex ^ 'd::finite ^ 'd"
  assumes S: "mspace.subspace S" and u: "\<And>a b. X $ a $ b \<noteq> 0 \<Longrightarrow> unit_matrix (a, b) \<in> S"
  shows "X \<in> S"
proof -
  have "mscale (X $ a $ b) (unit_matrix (a, b)) \<in> S" for a b
  proof (cases "X $ a $ b = 0")
    case True thus ?thesis using mspace.subspace_0[OF S] by simp
  next
    case False thus ?thesis using mspace.subspace_scale[OF S u] by blast
  qed
  hence "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. mscale (X $ a $ b) (unit_matrix (a, b))) \<in> S" by (intro mspace.subspace_sum[OF S])
  thus ?thesis unfolding matrix_units[symmetric] .
qed

lemma dim_pattern: "mspace.dim (pattern C) = card {(a, b). C a b}" for C :: "'d::finite \<Rightarrow> 'd \<Rightarrow> bool"
proof -
  let ?U = "unit_matrix ` {(a, b). C a b} :: (complex ^ 'd ^ 'd) set"
  have "pattern C = mspace.span ?U"
  proof
    show "pattern C \<subseteq> mspace.span ?U"
    proof
      fix X assume X: "X \<in> pattern C"
      show "X \<in> mspace.span ?U"
      proof (rule in_subspace_if_units[OF mspace.subspace_span])
        fix a b assume "X $ a $ b \<noteq> 0"
        hence "C a b" using X unfolding pattern_def by blast
        thus "unit_matrix (a, b) \<in> mspace.span ?U" by (intro mspace.span_base) blast
      qed
    qed
    show "mspace.span ?U \<subseteq> pattern C" by (rule mspace.span_minimal[OF _ subspace_pattern]) (auto simp: pattern_def)
  qed
  moreover have "mspace.independent ?U" by (rule mspace.independent_mono[OF mspace.independent_Basis]) blast
  ultimately have "mspace.dim (pattern C) = card ?U" by (metis mspace.dim_eq_card_independent mspace.dim_span)
  also have "\<dots> = card {(a, b). C a b}" by (rule card_image[OF inj_on_subset[OF unit_matrix_inj subset_UNIV]])
  finally show ?thesis .
qed

lemma sum_over_sum_type: "(\<Sum>i\<in>UNIV. g i) = (\<Sum>y\<in>UNIV. g (Inl y)) + (\<Sum>c\<in>UNIV. g (Inr c))" for g :: "'a::finite + 'b::finite \<Rightarrow> complex"
  unfolding UNIV_Plus_UNIV[symmetric] by (subst sum.Plus) simp_all

lemma partial_map_sandwich:
  fixes f g :: "'d::finite \<Rightarrow> 'd" and X :: "complex ^ 'd ^ 'd"
  shows "(adj (\<chi> k a. if k = f a then u a else 0) ** X ** (\<chi> k a. if k = g a then v a else 0)) $ a $ b = cnj (u a) * X $ f a $ g b * v b"
proof -
  have "(adj (\<chi> k a. if k = f a then u a else 0) ** X) $ a $ l = cnj (u a) * X $ f a $ l" for l
  proof -
    have "(adj (\<chi> k a. if k = f a then u a else 0) ** X) $ a $ l = (\<Sum>k\<in>UNIV. if k = f a then cnj (u a) * X $ k $ l else 0)"
      unfolding matrix_matrix_mult_def adj_def vec_lambda_beta by (intro sum.cong refl) simp
    thus ?thesis by simp
  qed
  hence "(adj (\<chi> k a. if k = f a then u a else 0) ** X ** (\<chi> k a. if k = g a then v a else 0)) $ a $ b = (\<Sum>l\<in>UNIV. if l = g b then cnj (u a) * X $ f a $ l * v b else 0)"
    unfolding matrix_matrix_mult_def[of "_ ** X"] vec_lambda_beta by (intro sum.cong refl) simp
  thus ?thesis by simp
qed

lemma commutes_with_all_scalar:
  fixes X :: "complex ^ 'd::finite ^ 'd"
  assumes "\<And>Y. X ** Y = Y ** X"
  shows "X \<in> mspace.span {mat 1}"
proof -
  have e: "(if j = b then X $ i $ a else 0) = (if i = a then X $ b $ j else 0)" for a b i j
  proof -
    have "(unit_matrix (a, b) ** X) $ i $ j = (\<Sum>k\<in>UNIV. if k = b then (if i = a then X $ k $ j else 0) else 0)"
      unfolding matrix_matrix_mult_def vec_lambda_beta by (rule sum.cong) auto
    thus ?thesis using assms[of "unit_matrix (a, b)"] mult_unit_matrix[of X a b i j] by simp
  qed
  fix c :: 'd
  have "X = mscale (X $ c $ c) (mat 1)"
    unfolding vec_eq_iff
  proof (intro allI)
    fix i j show "X $ i $ j = mscale (X $ c $ c) (mat 1) $ i $ j"
      using e[of c c i j] e[of j c i c] e[of i j i j] e[of i c i c] by (cases "i = j") (simp_all add: mat_def split: if_splits)
  qed
  thus ?thesis by (metis mspace.span_base mspace.span_scale singletonI)
qed

theorem one_dimensional_steps:
  assumes d: "3 \<le> CARD('d::finite)"
  shows "\<exists>A :: 'd + bool \<Rightarrow> complex ^ 'd ^ 'd. channel A \<and> mspace.dim (power_system A 0) = 1 \<and>
    (\<forall>k. 1 \<le> k \<and> k \<le> CARD('d) - 2 \<longrightarrow> mspace.dim (power_system A k) = 2 * CARD('d) + k) \<and>
    (\<forall>k\<ge>1. generated_algebra (power_system A k) = UNIV) \<and>
    (\<forall>k. mspace.dim (power_system A (Suc k) \<inter> centre (generated_algebra (power_system A (Suc k))))
       = mspace.dim (power_system A k \<inter> centre (generated_algebra (power_system A (Suc k)))))"
proof -
  define n where "n = CARD('d) - 1"
  have n: "2 \<le> n" "CARD('d) = Suc n" using d by (simp_all add: n_def)
  obtain h :: "nat \<Rightarrow> 'd" where h: "bij_betw h {0..<CARD('d)} UNIV" using ex_bij_betw_nat_finite[of "UNIV :: 'd set"] by auto
  define r where "r = the_inv_into {0..<CARD('d)} h"
  have rh: "r (h i) = i" if "i \<le> n" for i unfolding r_def using bij_betw_imp_inj_on[OF h] that n by (intro the_inv_into_f_f) auto
  have hr: "h (r a) = a" and rn: "r a \<le> n" for a
  proof -
    obtain i where "i \<le> n" "a = h i" using bij_betw_imp_surj_on[OF h] n by (metis UNIV_I atLeastLessThan_iff imageE less_Suc_eq_le)
    thus "h (r a) = a" "r a \<le> n" using rh by simp_all
  qed
  have ri: "r a = r b \<longleftrightarrow> a = b" for a b using hr by metis
  define l where "l = h n"
  have rl: "r a = n \<longleftrightarrow> a = l" for a unfolding l_def using hr rh[of n] by auto
  have rlt: "r a < n \<longleftrightarrow> a \<noteq> l" for a using rl[of a] rn[of a] by linarith
  define \<sigma> where "\<sigma> a = h (if Suc (r a) < n then Suc (r a) else 0)" for a
  have rs: "r (\<sigma> a) = (if Suc (r a) < n then Suc (r a) else 0)" for a unfolding \<sigma>_def by (rule rh) simp
  have sl: "\<sigma> a \<noteq> l" for a using rs[of a] rl[of "\<sigma> a"] n by (auto split: if_splits)
  have si: "\<sigma> a = \<sigma> b \<longleftrightarrow> a = b" if "a \<noteq> l" "b \<noteq> l" for a b
    using that rs[of a] rs[of b] ri[of a b] ri[of "\<sigma> a" "\<sigma> b"] rlt[of a] rlt[of b] by (auto split: if_splits)
  define f :: "'d + bool \<Rightarrow> 'd \<Rightarrow> 'd" where "f i a = (case i of Inl y \<Rightarrow> y | Inr _ \<Rightarrow> \<sigma> a)" for i a
  define w :: "'d + bool \<Rightarrow> 'd \<Rightarrow> complex" where "w i a = (case i of Inl y \<Rightarrow> if y \<noteq> l \<and> a = l then of_real (1 / sqrt (real n)) else 0
    | Inr b \<Rightarrow> if b then (if a \<noteq> l \<and> 1 \<le> r a then 1 else 0) else (if r a = 0 then 1 else 0))" for i a
  define A :: "'d + bool \<Rightarrow> complex ^ 'd ^ 'd" where "A i = (\<chi> k a. if k = f i a then w i a else 0)" for i
  have sand: "(adj (A i) ** X ** A j) $ a $ b = cnj (w i a) * X $ f i a $ f j b * w j b" for i j X a b
    unfolding A_def by (rule partial_map_sandwich)
  have l0: "r l \<noteq> 0" using rl[of l] n by simp
  have nn: "of_real (1 / sqrt (real n)) * of_real (1 / sqrt (real n)) = (1 / of_nat n :: complex)"
  proof -
    have "1 / sqrt (real n) * (1 / sqrt (real n)) = 1 / real n" using n by (simp add: real_sqrt_mult[symmetric])
    hence "complex_of_real (1 / sqrt (real n) * (1 / sqrt (real n))) = of_real (1 / real n)" by simp
    thus ?thesis unfolding of_real_mult by simp
  qed
  have ch: "channel A"
  proof -
    have e: "(adj (A i) ** A i) $ a $ b = cnj (w i a) * (if f i a = f i b then 1 else 0) * w i b" for i a b
      using sand[of i "mat 1" i a b] unfolding matrix_mul_rid by (simp add: mat_def)
    have "(\<Sum>i\<in>UNIV. adj (A i) ** A i) $ a $ b = mat 1 $ a $ b" for a b
    proof -
      have "(\<Sum>i\<in>UNIV. adj (A i) ** A i) $ a $ b = (\<Sum>y\<in>UNIV. cnj (w (Inl y) a) * w (Inl y) b) + (\<Sum>c\<in>UNIV. cnj (w (Inr c) a) * (if \<sigma> a = \<sigma> b then 1 else 0) * w (Inr c) b)"
        unfolding sum_matrix_entry e sum_over_sum_type by (simp add: f_def)
      also have "(\<Sum>y\<in>UNIV. cnj (w (Inl y) a) * w (Inl y) b) = (if a = l \<and> b = l then 1 else 0)"
      proof -
        have "(\<Sum>y\<in>UNIV. cnj (w (Inl y) a) * w (Inl y) b) = (\<Sum>y\<in>UNIV. if y \<in> UNIV - {l} then (if a = l \<and> b = l then 1 / of_nat n else 0) else 0)"
          unfolding w_def by (intro sum.cong refl) (simp add: nn del: of_real_divide)
        also have "\<dots> = (\<Sum>y\<in>UNIV - {l}. if a = l \<and> b = l then 1 / of_nat n else 0)" by (subst sum.inter_restrict[symmetric]) simp_all
        also have "\<dots> = (if a = l \<and> b = l then 1 else 0)" using n by (simp add: card_Diff_singleton)
        finally show ?thesis .
      qed
      also have "(\<Sum>c\<in>UNIV. cnj (w (Inr c) a) * (if \<sigma> a = \<sigma> b then 1 else 0) * w (Inr c) b) = (if a \<noteq> l \<and> a = b then 1 else 0)"
        using si[of a b] l0 ri[of a b] by (auto simp: w_def UNIV_bool)
      finally show ?thesis by (auto simp: mat_def)
    qed
    thus ?thesis unfolding channel_def vec_eq_iff by blast
  qed
  define T :: "nat \<Rightarrow> (complex ^ 'd ^ 'd) set" where "T k = {X. (\<forall>a b. a \<noteq> b \<and> a \<noteq> l \<and> b \<noteq> l \<longrightarrow> X $ a $ b = 0) \<and>
    (\<forall>a b. 1 \<le> r a \<and> r a + k \<le> n \<and> 1 \<le> r b \<and> r b + k \<le> n \<longrightarrow> X $ a $ a = X $ b $ b)}" for k
  have T_sub: "mspace.subspace (T k)" for k
  proof (rule mspace.subspaceI)
    show "0 \<in> T k" by (simp add: T_def)
    fix X Y c assume X: "X \<in> T k" and Y: "Y \<in> T k"
    have "X $ a $ b = 0" "Y $ a $ b = 0" if "a \<noteq> b \<and> a \<noteq> l \<and> b \<noteq> l" for a b using X Y that unfolding T_def by blast+
    moreover have "X $ a $ a = X $ b $ b" "Y $ a $ a = Y $ b $ b" if "1 \<le> r a \<and> r a + k \<le> n \<and> 1 \<le> r b \<and> r b + k \<le> n" for a b
      using X Y that unfolding T_def by blast+
    ultimately show "X + Y \<in> T k" unfolding T_def mem_Collect_eq vector_add_component by (metis add_0)
  next
    fix X c assume X: "X \<in> T k"
    show "mscale c X \<in> T k" using X unfolding T_def mem_Collect_eq mscale_entry by (metis mult_zero_right)
  qed
  have T_mono: "T k \<subseteq> T (Suc k)" for k
  proof
    fix X assume X: "X \<in> T k"
    have "X $ a $ a = X $ b $ b" if "1 \<le> r a \<and> r a + Suc k \<le> n \<and> 1 \<le> r b \<and> r b + Suc k \<le> n" for a b
    proof -
      have "1 \<le> r a \<and> r a + k \<le> n \<and> 1 \<le> r b \<and> r b + k \<le> n" using that by simp
      thus ?thesis using X unfolding T_def by blast
    qed
    thus "X \<in> T (Suc k)" using X unfolding T_def by blast
  qed
  have step: "adj (A i) ** X ** A j \<in> T (Suc k)" if X: "X \<in> T k" and k: "1 \<le> k \<or> X \<in> mspace.span {mat 1}" for X k i j
  proof -
    have c0: "(adj (A i) ** X ** A j) $ a $ b = 0" if "a \<noteq> b" "a \<noteq> l" "b \<noteq> l" for a b
    proof -
      have "X $ \<sigma> a $ \<sigma> b = 0" using X sl si[of a b] that unfolding T_def by blast
      thus ?thesis unfolding sand using that by (cases i; cases j) (simp_all add: f_def w_def)
    qed
    have c1: "(adj (A i) ** X ** A j) $ a $ a = (adj (A i) ** X ** A j) $ b $ b" if a: "1 \<le> r a" "r a + Suc k \<le> n" and b: "1 \<le> r b" "r b + Suc k \<le> n" for a b
    proof -
      have "X $ \<sigma> a $ \<sigma> a = X $ \<sigma> b $ \<sigma> b"
      proof (cases "1 \<le> k")
        case True
        hence "r (\<sigma> a) = Suc (r a)" "r (\<sigma> b) = Suc (r b)" using a b unfolding rs by simp_all
        hence "1 \<le> r (\<sigma> a) \<and> r (\<sigma> a) + k \<le> n \<and> 1 \<le> r (\<sigma> b) \<and> r (\<sigma> b) + k \<le> n" using a b by simp
        thus ?thesis using X unfolding T_def by blast
      next
        case False
        then obtain c where "X = mscale c (mat 1)" using k by (auto simp: mspace.span_singleton)
        thus ?thesis by (simp add: mat_def)
      qed
      moreover have "a \<noteq> l" "b \<noteq> l" using a b rl[of a] rl[of b] by auto
      ultimately show ?thesis unfolding sand using a b by (cases i; cases j) (simp_all add: f_def w_def)
    qed
    show ?thesis unfolding T_def using c0 c1 by blast
  qed
  have upper: "power_system A (Suc k) \<subseteq> T (Suc k)" for k
  proof (induction k)
    case 0
    have "X \<in> T 0" if "X \<in> mspace.span {mat 1}" for X using that by (auto simp: mspace.span_singleton T_def mat_def)
    thus ?case unfolding power_system.simps by (intro mspace.span_minimal[OF _ T_sub]) (use step[where k = 0] in auto)
  next
    case (Suc k)
    show ?case unfolding power_system.simps(2)[of A "Suc k"] by (intro mspace.span_minimal[OF _ T_sub]) (use step[where k = "Suc k"] Suc in auto)
  qed
  let ?S = "power_system A"
  have S1: "adj (A i) ** mat 1 ** A j \<in> ?S 1" for i j using power_system_sandwich[of "mat 1" A 0 i j] by (simp add: mspace.span_base)
  have mono: "?S 1 \<subseteq> ?S k" if "1 \<le> k" for k by (rule power_system_mono[OF ch that])
  have r0: "r a = 0 \<longleftrightarrow> a = h 0" for a using hr[of a] rh[of 0] by auto
  have u0: "unit_matrix (h 0, h 0) \<in> ?S 1"
  proof -
    have "unit_matrix (h 0, h 0) = adj (A (Inr False)) ** mat 1 ** A (Inr False)"
      unfolding vec_eq_iff sand by (auto simp: f_def w_def mat_def r0)
    thus ?thesis using S1 by simp
  qed
  have sc: "mscale c X \<in> ?S 1" if "X \<in> ?S 1" for c X using mspace.subspace_scale[OF subspace_power_system that] .
  have n0: "complex_of_real (1 / sqrt (real n)) \<noteq> 0" using n by simp
  have ul: "unit_matrix (a, l) \<in> ?S 1" if a: "a \<noteq> l" for a
  proof -
    define i :: "'d + bool" where "i = Inr (1 \<le> r a)"
    have "unit_matrix (a, l) = mscale (1 / of_real (1 / sqrt (real n))) (adj (A i) ** mat 1 ** A (Inl (\<sigma> a)))"
      unfolding vec_eq_iff
    proof (intro allI)
      fix p q
      have "w i p * (if \<sigma> p = \<sigma> a then 1 else 0) = (if p = a then 1 else 0)"
        using si[of p a] a l0 by (auto simp: i_def w_def)
      moreover have "cnj (w i p) = w i p" by (simp add: i_def w_def)
      ultimately show "unit_matrix (a, l) $ p $ q = mscale (1 / of_real (1 / sqrt (real n))) (adj (A i) ** mat 1 ** A (Inl (\<sigma> a))) $ p $ q"
        unfolding mscale_entry sand using sl[of a] n by (auto simp: f_def i_def w_def mat_def split: if_splits)
    qed
    thus ?thesis using sc[OF S1] by simp
  qed
  have ul': "unit_matrix (l, a) \<in> ?S 1" if "a \<noteq> l" for a using power_system_adj[OF ul[OF that]] unfolding adj_unit .
  have ull: "unit_matrix (l, l) \<in> ?S 1"
  proof -
    have "h 0 \<noteq> l" using rl[of "h 0"] rh[of 0] n by auto
    hence "unit_matrix (l, l) = mscale (of_nat n) (adj (A (Inl (h 0))) ** mat 1 ** A (Inl (h 0)))"
      unfolding vec_eq_iff mscale_entry sand using n nn by (auto simp: f_def w_def mat_def simp del: of_real_divide)
    thus ?thesis using sc[OF S1] by simp
  qed
  have last: "unit_matrix (a, b) \<in> ?S 1" if "a = l \<or> b = l" for a b using that ul[of a] ul'[of b] ull by auto
  have rest: "Z \<in> ?S k" if k: "1 \<le> k" and Z: "\<And>a b. a \<noteq> b \<Longrightarrow> a \<noteq> l \<Longrightarrow> b \<noteq> l \<Longrightarrow> Z $ a $ b = 0" "\<And>a. 1 \<le> r a \<Longrightarrow> a \<noteq> l \<Longrightarrow> Z $ a $ a = 0" for Z k
  proof (rule in_subspace_if_units[OF subspace_power_system])
    fix a b assume z: "Z $ a $ b \<noteq> 0"
    have "a = l \<or> b = l \<or> (a = h 0 \<and> b = h 0)"
    proof (rule ccontr)
      assume c: "\<not> ?thesis"
      hence "a = b" using z Z(1) by blast
      moreover from this c z Z(2)[of a] have "r a = 0" by fastforce
      ultimately show False using c hr[of a] by simp
    qed
    hence "unit_matrix (a, b) \<in> ?S 1" using last u0 by blast
    thus "unit_matrix (a, b) \<in> ?S k" using mono[OF k] by blast
  qed
  have lower: "T (Suc k) \<subseteq> ?S (Suc k)" for k
  proof (induction k)
    case 0
    show ?case
    proof
      fix Y assume Y: "Y \<in> T (Suc 0)"
      let ?P = "adj (A (Inr True)) ** mat 1 ** A (Inr True)"
      let ?c = "Y $ h 1 $ h 1"
      have "Y - mscale ?c ?P \<in> ?S (Suc 0)"
      proof (rule rest)
        fix a b assume "a \<noteq> b" "a \<noteq> l" "b \<noteq> l"
        thus "(Y - mscale ?c ?P) $ a $ b = 0" using Y si[of a b] by (simp add: T_def sand f_def mat_def)
      next
        fix a assume a: "1 \<le> r a" "a \<noteq> l"
        have "1 \<le> r a \<and> r a + Suc 0 \<le> n \<and> 1 \<le> r (h 1) \<and> r (h 1) + Suc 0 \<le> n" using a rlt[of a] rh[of 1] n by simp
        hence "Y $ a $ a = ?c" using Y unfolding T_def by blast
        thus "(Y - mscale ?c ?P) $ a $ a = 0" using a by (simp add: sand f_def w_def mat_def)
      qed simp
      moreover have "mscale ?c ?P \<in> ?S (Suc 0)" using sc[OF S1] by simp
      ultimately have "(Y - mscale ?c ?P) + mscale ?c ?P \<in> ?S (Suc 0)" by (rule mspace.subspace_add[OF subspace_power_system])
      thus "Y \<in> ?S (Suc 0)" by simp
    qed
  next
    case (Suc k)
    show ?case
    proof
      fix Y assume Y: "Y \<in> T (Suc (Suc k))"
      define v where "v i = Y $ h i $ h i" for i
      define x where "x c = (if r c = 0 then v (n - 1) else if r c = 1 then v 1 else if c = l then 0 else v (r c - 1))" for c
      define X :: "complex ^ 'd ^ 'd" where "X = (\<chi> a b. if a = b then x a else 0)"
      have v: "v i = v j" if "1 \<le> i" "i + Suc (Suc k) \<le> n" "1 \<le> j" "j + Suc (Suc k) \<le> n" for i j
      proof -
        have "1 \<le> r (h i) \<and> r (h i) + Suc (Suc k) \<le> n \<and> 1 \<le> r (h j) \<and> r (h j) + Suc (Suc k) \<le> n" using that rh[of i] rh[of j] by simp
        thus ?thesis using Y unfolding T_def v_def by blast
      qed
      have "X \<in> T (Suc k)"
      proof -
        have "x a = v 1" if "1 \<le> r a" "r a + Suc k \<le> n" for a
        proof (cases "r a = 1")
          case False
          have "a \<noteq> l" using that rl[of a] by auto
          hence "x a = v (r a - 1)" using False that by (simp add: x_def)
          also have "\<dots> = v 1" by (rule v) (use False that in simp_all)
          finally show ?thesis .
        qed (simp add: x_def)
        thus ?thesis by (simp add: T_def X_def)
      qed
      hence "X \<in> ?S (Suc k)" using Suc by blast
      hence P: "adj (A (Inr True)) ** X ** A (Inr True) \<in> ?S (Suc (Suc k))" by (rule power_system_sandwich)
      have "Y - adj (A (Inr True)) ** X ** A (Inr True) \<in> ?S (Suc (Suc k))"
      proof (rule rest)
        fix a b assume "a \<noteq> b" "a \<noteq> l" "b \<noteq> l"
        thus "(Y - adj (A (Inr True)) ** X ** A (Inr True)) $ a $ b = 0" using Y si[of a b] by (simp add: T_def sand f_def X_def)
      next
        fix a assume a: "1 \<le> r a" "a \<noteq> l"
        have "x (\<sigma> a) = v (r a)"
        proof (cases "Suc (r a) < n")
          case True
          thus ?thesis using a sl[of a] rs[of a] by (simp add: x_def)
        next
          case False
          hence "r a = n - 1" using rlt[of a] a by simp
          thus ?thesis using False rs[of a] by (simp add: x_def)
        qed
        hence "x (\<sigma> a) = Y $ a $ a" by (simp add: v_def hr)
        thus "(Y - adj (A (Inr True)) ** X ** A (Inr True)) $ a $ a = 0" using a by (simp add: sand f_def w_def X_def)
      qed simp
      from mspace.subspace_add[OF subspace_power_system this P] show "Y \<in> ?S (Suc (Suc k))" by simp
    qed
  qed
  have ST: "?S k = T k" if "1 \<le> k" for k using upper[of "k - 1"] lower[of "k - 1"] that by auto
  have dstep: "mspace.dim (T (Suc k)) = Suc (mspace.dim (T k))" if k: "1 \<le> k" "k + 2 \<le> n" for k
  proof -
    define j where "j = h (n - k)"
    have j: "r j = n - k" "j \<noteq> l" unfolding j_def using rh[of "n - k"] rl[of "h (n - k)"] k by auto
    have j1: "j \<noteq> h 1" using j(1) rh[of 1] k n by auto
    have j': "r j + k \<le> n" "1 \<le> r j" using j k by auto
    let ?E = "unit_matrix (j, j) :: complex ^ 'd ^ 'd"
    have "?E \<notin> T k"
    proof
      assume "?E \<in> T k"
      moreover have "1 \<le> r j \<and> r j + k \<le> n \<and> 1 \<le> r (h 1) \<and> r (h 1) + k \<le> n" using j' rh[of 1] k n by simp
      ultimately have "?E $ j $ j = ?E $ h 1 $ h 1" unfolding T_def by blast
      thus False using j1 by simp
    qed
    moreover have "T (Suc k) = mspace.span (insert ?E (T k))"
    proof
      show "mspace.span (insert ?E (T k)) \<subseteq> T (Suc k)"
      proof (rule mspace.span_minimal[OF _ T_sub])
        have "?E $ a $ a = 0" if "r a + Suc k \<le> n" for a using that j(1) k by auto
        hence "?E \<in> T (Suc k)" unfolding T_def mem_Collect_eq by (metis prod.inject unit_matrix_entry)
        thus "insert ?E (T k) \<subseteq> T (Suc k)" using T_mono by blast
      qed
      show "T (Suc k) \<subseteq> mspace.span (insert ?E (T k))"
      proof
        fix Y assume Y: "Y \<in> T (Suc k)"
        define c where "c = Y $ j $ j - Y $ h 1 $ h 1"
        have "Y - mscale c ?E \<in> T k"
        proof -
          have "(Y - mscale c ?E) $ a $ a = Y $ h 1 $ h 1" if a: "1 \<le> r a" "r a + k \<le> n" for a
          proof (cases "a = j")
            case False
            hence "r a \<noteq> n - k" using j(1) ri by metis
            hence "1 \<le> r a \<and> r a + Suc k \<le> n \<and> 1 \<le> r (h 1) \<and> r (h 1) + Suc k \<le> n" using a rh[of 1] k n by simp
            hence "Y $ a $ a = Y $ h 1 $ h 1" using Y unfolding T_def by blast
            thus ?thesis using False by simp
          qed (simp add: c_def)
          moreover have "(Y - mscale c ?E) $ a $ b = 0" if "a \<noteq> b" "a \<noteq> l" "b \<noteq> l" for a b using Y that by (auto simp: T_def)
          ultimately show ?thesis unfolding T_def by simp
        qed
        hence "(Y - mscale c ?E) + mscale c ?E \<in> mspace.span (insert ?E (T k))"
          by (intro mspace.span_add mspace.span_scale) (simp_all add: mspace.span_base)
        thus "Y \<in> mspace.span (insert ?E (T k))" by simp
      qed
    qed
    moreover have "mspace.span (T k) = T k" using T_sub[of k] by (rule mspace.span_eq_iff[THEN iffD2])
    ultimately show ?thesis by (simp only: mspace.dim_span mspace.dim_insert if_False)
  qed
  have top: "mspace.dim (T (n - 1)) = 3 * n + 1"
  proof -
    have one: "a = b" if "1 \<le> r a \<and> r a + (n - 1) \<le> n \<and> 1 \<le> r b \<and> r b + (n - 1) \<le> n" for a b
    proof -
      have "r a = 1" "r b = 1" using that n by linarith+
      thus ?thesis using ri by metis
    qed
    have "T (n - 1) = pattern (\<lambda>a b. a = b \<or> a = l \<or> b = l)" unfolding T_def pattern_def using one by blast
    hence "mspace.dim (T (n - 1)) = card {(a, b). a = b \<or> a = l \<or> b = l}" by (simp only: dim_pattern)
    also have "{(a, b). a = b \<or> a = l \<or> b = l} = (\<lambda>a. (a, a)) ` UNIV \<union> ((\<lambda>a. (a, l)) ` (UNIV - {l}) \<union> (\<lambda>a. (l, a)) ` (UNIV - {l}))" by auto
    also have "card \<dots> = CARD('d) + ((CARD('d) - 1) + (CARD('d) - 1))"
      by (subst card_Un_disjoint, simp, simp, blast, subst card_Un_disjoint, simp, simp, blast) (simp add: card_image inj_on_def card_Diff_singleton)
    finally show ?thesis unfolding n by simp
  qed
  have dims: "mspace.dim (T (Suc m)) = mspace.dim (T 1) + m" if "Suc m \<le> n - 1" for m
    using that
  proof (induction m)
    case (Suc m)
    have "mspace.dim (T (Suc (Suc m))) = Suc (mspace.dim (T (Suc m)))" by (rule dstep) (use Suc.prems in simp_all)
    thus ?case using Suc by simp
  qed simp
  have "Suc (n - 2) = n - 1" using n by linarith
  hence "mspace.dim (T 1) + (n - 2) = 3 * n + 1" using dims[of "n - 2"] top by simp
  hence d1: "mspace.dim (T 1) = 2 * n + 3" using n by linarith
  have D: "mspace.dim (?S k) = 2 * CARD('d) + k" if k: "1 \<le> k" "k \<le> CARD('d) - 2" for k
    unfolding ST[OF k(1)] using dims[of "k - 1"] d1 k n by simp
  have gen: "generated_algebra (?S k) = UNIV" if k: "1 \<le> k" for k
  proof -
    let ?G = "generated_algebra (?S k)"
    have G: "matrix_algebra ?G" "?S k \<subseteq> ?G" using generated_algebra_algebra[of "?S k"] by blast+
    have "unit_matrix (a, l) ** unit_matrix (l, b) \<in> ?G" for a b
      using last[of a l] last[of l b] mono[OF k] G unfolding matrix_algebra_def by blast
    hence u: "unit_matrix (a, b) \<in> ?G" for a b unfolding unit_mult by simp
    have "X \<in> ?G" for X by (rule in_subspace_if_units[OF _ u]) (use G(1) in \<open>simp add: matrix_algebra_def\<close>)
    thus ?thesis by blast
  qed
  have cen: "?S k \<inter> centre UNIV = mspace.span {mat 1}" for k
  proof
    show "?S k \<inter> centre UNIV \<subseteq> mspace.span {mat 1}" using commutes_with_all_scalar unfolding centre_def commutant_def by blast
    have "mscale c (mat 1) ** Y = Y ** mscale c (mat 1)" for c and Y :: "complex ^ 'd ^ 'd" by (simp add: mult_mscale)
    thus "mspace.span {mat 1} \<subseteq> ?S k \<inter> centre UNIV"
      using mspace.subspace_scale[OF subspace_power_system one_in_power_system[OF ch]] by (auto simp: mspace.span_singleton centre_def commutant_def)
  qed
  have "mat 1 \<noteq> (0 :: complex ^ 'd ^ 'd)" by (simp add: vec_eq_iff mat_def)
  hence z: "mspace.dim (?S 0) = 1" by (simp add: mspace.dim_insert mspace.dim_span)
  have "generated_algebra (?S (Suc k)) = UNIV" for k by (rule gen) simp
  thus ?thesis using ch z D gen cen by (intro exI[of _ A]) (simp del: power_system.simps)
qed

end
