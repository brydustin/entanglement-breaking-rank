theory Diagonal_Algebras
  imports Weighted_Cycles
begin

section \<open>Matrices that are diagonal in an orthonormal basis\<close>

definition basis_on :: "'k set \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> bool" where
  "basis_on K y \<longleftrightarrow> finite K \<and> (\<forall>j\<in>K. \<forall>k\<in>K. cinner (y j) (y k) = (if j = k then 1 else 0)) \<and>
     (\<forall>v. (\<Sum>k\<in>K. cinner (y k) v *s y k) = v)"

definition diagonal_on :: "'k set \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> bool" where
  "diagonal_on K y B \<longleftrightarrow> (\<forall>k\<in>K. \<exists>\<beta>. B *v y k = \<beta> *s y k)"

definition unbiased_to :: "'k set \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> complex ^ 'd \<Rightarrow> bool" where
  "unbiased_to K y v \<longleftrightarrow> (\<forall>k\<in>K. (cmod (cinner (y k) v))\<^sup>2 = 1 / CARD('d))"

definition spectral :: "'k set \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> ('k \<Rightarrow> complex) \<Rightarrow> complex ^ 'd ^ 'd" where
  "spectral K y \<beta> = (\<Sum>k\<in>K. mscale (\<beta> k) (outer (y k) (y k)))"

text \<open>The matrix \<open>mover K y u v\<close> is the diagonal matrix that maps $u$ to $v$.\<close>

definition mover :: "'k set \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd ^ 'd" where
  "mover K y u v = spectral K y (\<lambda>k. cinner (y k) v / cinner (y k) u)"

lemma spectral_vector: "spectral K y \<beta> *v v = (\<Sum>k\<in>K. (\<beta> k * cinner (y k) v) *s y k)"
  unfolding spectral_def sum_matrix_vector by (simp add: mscale_vector cinner_outer vec.scale_scale)

lemma spectral_form: "cinner u (spectral K y \<beta> *v v) = (\<Sum>k\<in>K. \<beta> k * cinner (y k) v * cinner u (y k))"
  unfolding spectral_vector cinner_sum cinner_scale_right ..

lemma adj_spectral: "adj (spectral K y \<beta>) = spectral K y (\<lambda>k. cnj (\<beta> k))"
  by (simp add: spectral_def adj_def outer_def vec_eq_iff mult_ac)

lemma spectral_on_basis:
  assumes "basis_on K y" "j \<in> K"
  shows "spectral K y \<beta> *v y j = \<beta> j *s y j"
proof -
  have "spectral K y \<beta> *v y j = (\<Sum>k\<in>K. if k = j then \<beta> j *s y j else 0)"
    unfolding spectral_vector using assms by (intro sum.cong refl) (simp add: basis_on_def)
  thus ?thesis using assms by (simp add: basis_on_def)
qed

lemma equal_on_basis:
  fixes A B :: "complex ^ 'd::finite ^ 'd"
  assumes K: "basis_on K y" and eq: "\<And>k. k \<in> K \<Longrightarrow> A *v y k = B *v y k"
  shows "A = B"
  unfolding matrix_eq
proof
  fix v
  have v: "v = (\<Sum>k\<in>K. cinner (y k) v *s y k)" using K unfolding basis_on_def by simp
  have "A *v (\<Sum>k\<in>K. cinner (y k) v *s y k) = B *v (\<Sum>k\<in>K. cinner (y k) v *s y k)"
    unfolding matrix_vector_sum matrix_vector_scale by (intro sum.cong refl) (simp only: eq)
  thus "A *v v = B *v v" by (simp only: v[symmetric])
qed

lemma diagonal_spectral:
  assumes "basis_on K y" "diagonal_on K y B"
  obtains \<beta> where "B = spectral K y \<beta>"
proof -
  from bchoice[OF assms(2)[unfolded diagonal_on_def]] obtain \<beta> where \<beta>: "\<And>k. k \<in> K \<Longrightarrow> B *v y k = \<beta> k *s y k" by blast
  have "B = spectral K y \<beta>" by (rule equal_on_basis[OF assms(1)]) (simp add: \<beta> spectral_on_basis[OF assms(1)])
  thus ?thesis by (rule that)
qed

lemma spectral_diagonal: "basis_on K y \<Longrightarrow> diagonal_on K y (spectral K y \<beta>)"
  unfolding diagonal_on_def by (intro ballI exI) (rule spectral_on_basis)

lemma diagonal_mult: "diagonal_on K y A \<Longrightarrow> diagonal_on K y B \<Longrightarrow> diagonal_on K y (A ** B)"
  unfolding diagonal_on_def
proof
  fix k assume A: "\<forall>k\<in>K. \<exists>\<beta>. A *v y k = \<beta> *s y k" and B: "\<forall>k\<in>K. \<exists>\<beta>. B *v y k = \<beta> *s y k" and k: "k \<in> K"
  obtain a b where "A *v y k = a *s y k" "B *v y k = b *s y k" using A B k by blast
  hence "(A ** B) *v y k = (b * a) *s y k" by (simp add: matrix_vector_mul_assoc[symmetric] matrix_vector_scale vec.scale_scale)
  thus "\<exists>\<beta>. (A ** B) *v y k = \<beta> *s y k" ..
qed

lemma diagonal_one: "diagonal_on K y (mscale c (mat 1))"
  unfolding diagonal_on_def by (auto simp: mscale_vector)

lemma diagonal_power: "diagonal_on K y A \<Longrightarrow> diagonal_on K y (matrix_power A n)"
proof (induction n)
  case 0 show ?case unfolding diagonal_on_def by (auto intro: exI[of _ 1])
qed (simp add: diagonal_mult)

lemma diagonal_add: "diagonal_on K y A \<Longrightarrow> diagonal_on K y B \<Longrightarrow> diagonal_on K y (A + mscale c B)"
  unfolding diagonal_on_def
proof
  fix k assume A: "\<forall>k\<in>K. \<exists>\<beta>. A *v y k = \<beta> *s y k" and B: "\<forall>k\<in>K. \<exists>\<beta>. B *v y k = \<beta> *s y k" and k: "k \<in> K"
  obtain a b where "A *v y k = a *s y k" "B *v y k = b *s y k" using A B k by blast
  hence "(A + mscale c B) *v y k = (a + c * b) *s y k" by (simp add: matrix_vector_mult_add_rdistrib mscale_vector vec.scale_left_distrib vec.scale_scale)
  thus "\<exists>\<beta>. (A + mscale c B) *v y k = \<beta> *s y k" ..
qed

lemma diagonal_commute:
  assumes K: "basis_on K y" and A: "diagonal_on K y A" and B: "diagonal_on K y B"
  shows "A *v (B *v v) = B *v (A *v v)"
proof -
  have "A ** B = B ** A"
  proof (rule equal_on_basis[OF K])
    fix k assume k: "k \<in> K"
    obtain a b where "A *v y k = a *s y k" "B *v y k = b *s y k" using A B k unfolding diagonal_on_def by blast
    thus "(A ** B) *v y k = (B ** A) *v y k" by (simp add: matrix_vector_mul_assoc[symmetric] matrix_vector_scale vec.scale_scale mult.commute)
  qed
  thus ?thesis by (simp add: matrix_vector_mul_assoc)
qed

lemma unbiased_nonzero: "unbiased_to K y v \<Longrightarrow> k \<in> K \<Longrightarrow> cinner (y k) v \<noteq> 0"
  unfolding unbiased_to_def by force

text \<open>A diagonal matrix is determined by its value at an unbiased vector.\<close>

lemma diagonal_determined:
  assumes K: "basis_on K y" and A: "diagonal_on K y A" and B: "diagonal_on K y B" and u: "unbiased_to K y u" and eq: "A *v u = B *v u"
  shows "A = B"
proof -
  obtain a where a: "A = spectral K y a" by (rule diagonal_spectral[OF K A])
  obtain b where b: "B = spectral K y b" by (rule diagonal_spectral[OF K B])
  have "a j = b j" if j: "j \<in> K" for j
  proof -
    have c: "cinner (y j) (spectral K y \<beta> *v u) = \<beta> j * cinner (y j) u" for \<beta>
    proof -
      have "cinner (y j) (spectral K y \<beta> *v u) = (\<Sum>k\<in>K. if k = j then \<beta> j * cinner (y j) u else 0)"
        unfolding spectral_form using K j by (intro sum.cong refl) (simp add: basis_on_def)
      thus ?thesis using K j by (simp add: basis_on_def)
    qed
    have "a j * cinner (y j) u = b j * cinner (y j) u" using eq unfolding a b by (simp add: c[symmetric])
    thus ?thesis using unbiased_nonzero[OF u j] by simp
  qed
  thus ?thesis unfolding a b spectral_def by simp
qed

lemma mover_diagonal: "basis_on K y \<Longrightarrow> diagonal_on K y (mover K y u v)"
  unfolding mover_def by (rule spectral_diagonal)

lemma mover_moves:
  assumes K: "basis_on K y" and u: "unbiased_to K y u"
  shows "mover K y u v *v u = v"
proof -
  have "mover K y u v *v u = (\<Sum>k\<in>K. cinner (y k) v *s y k)"
    unfolding mover_def spectral_vector by (intro sum.cong refl) (simp add: unbiased_nonzero[OF u])
  thus ?thesis using K by (simp add: basis_on_def)
qed

lemma mover_unique:
  assumes K: "basis_on K y" and u: "unbiased_to K y u" and B: "diagonal_on K y B" and v: "B *v u = c *s v"
  shows "B = mscale c (mover K y u v)"
proof (rule diagonal_determined[OF K B _ u])
  have "diagonal_on K y (0 + mscale c (mover K y u v))" by (rule diagonal_add[OF _ mover_diagonal[OF K]]) (auto simp: diagonal_on_def intro: exI[of _ 0])
  thus "diagonal_on K y (mscale c (mover K y u v))" by simp
  show "B *v u = mscale c (mover K y u v) *v u" by (simp add: v mscale_vector mover_moves[OF K u])
qed

lemma unbiased_form:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on K y" and B: "diagonal_on K y B" and v: "unbiased_to K y v"
  shows "cinner v (B *v v) = trace B / CARD('d)"
proof -
  obtain b where b: "B = spectral K y b" by (rule diagonal_spectral[OF K B])
  have "cinner v (B *v v) = (\<Sum>k\<in>K. b k * of_real (1 / CARD('d)))"
    unfolding b spectral_form
  proof (intro sum.cong refl)
    fix k assume "k \<in> K"
    hence "cinner (y k) v * cinner v (y k) = of_real (1 / CARD('d))" using v unfolding unbiased_to_def cinner_mult_flip by simp
    thus "b k * cinner (y k) v * cinner v (y k) = b k * of_real (1 / CARD('d))" by (simp only: mult.assoc)
  qed
  moreover have "trace B = (\<Sum>k\<in>K. b k)"
    unfolding b spectral_def trace_sum trace_mscale Finite_Test.trace_outer using K by (simp add: basis_on_def)
  ultimately show ?thesis by (simp add: sum_divide_distrib)
qed

lemma mover_unitary:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on K y" and u: "unbiased_to K y u" and v: "unbiased_to K y v"
  shows "adj (mover K y u v) ** mover K y u v = mat 1"
proof (rule equal_on_basis[OF K])
  fix k assume k: "k \<in> K"
  let ?w = "cinner (y k) v / cinner (y k) u"
  have "cmod (cinner (y k) v) = cmod (cinner (y k) u)"
    using u v k unfolding unbiased_to_def by (metis norm_ge_zero power2_eq_iff_nonneg)
  moreover have "cmod (cinner (y k) u) \<noteq> 0" using unbiased_nonzero[OF u k] by simp
  ultimately have "cmod ?w = 1" by (simp add: norm_divide)
  hence "cnj ?w * ?w = 1" using complex_norm_square[of ?w] by (simp add: mult.commute)
  thus "(adj (mover K y u v) ** mover K y u v) *v y k = mat 1 *v y k"
    unfolding mover_def adj_spectral matrix_vector_mul_assoc[symmetric] spectral_on_basis[OF K k] matrix_vector_scale vec.scale_scale by (simp add: mult.commute)
qed

section \<open>Diagonal matrices whose sum has rank one\<close>

text \<open>Let $M$ and $M'$ be diagonal in two bases, and let $M+M'$ map $w$ to $\langle u,w\rangle v$. The two matrices that map $u$ to
$v$ then agree up to a factor on $u^\perp$.\<close>

definition tied :: "'k set \<Rightarrow> 'k set \<Rightarrow> ('k \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex \<Rightarrow> bool" where
  "tied K K' y u v c \<longleftrightarrow> c \<noteq> 0 \<and> c \<noteq> 1 \<and>
     (\<forall>w. mover K y u v *v w = c *s (mover K' y u v *v w) + ((1 - c) * cinner u w) *s v)"

theorem tied_if_sum:
  fixes y :: "'k \<Rightarrow> complex ^ 'd::finite"
  assumes K: "basis_on K y" "unbiased_to K y u" and K': "basis_on K' y" "unbiased_to K' y u"
    and uv: "cinner u u = 1" "cinner v v = 1" "cinner u v = 0"
    and M: "diagonal_on K y M" and M': "diagonal_on K' y M'" and sum: "\<And>w. M *v w + M' *v w = cinner u w *s v"
  shows "\<exists>c. tied K K' y u v c"
proof -
  have normal: "adj B *v (B *v w) = B *v (adj B *v w)" if "basis_on L y" "diagonal_on L y B" for L B w
  proof -
    note L = that
    obtain b where b: "B = spectral L y b" by (rule diagonal_spectral[OF L])
    show ?thesis by (rule diagonal_commute[OF L(1) _ L(2)]) (simp add: b adj_spectral spectral_diagonal[OF L(1)])
  qed
  have vu: "cinner v u = 0" by (rule cinner_zero_flip[OF uv(3)])
  have M'w: "M' *v w = cinner u w *s v - M *v w" for w using sum[of w] by (simp add: algebra_simps)
  have M'eq: "M' = outer v u - M" unfolding matrix_eq matrix_vector_mult_diff_rdistrib cinner_outer M'w by simp
  have aM'w: "adj M' *v w = cinner v w *s u - adj M *v w" for w
    unfolding M'eq adj_minus matrix_vector_mult_diff_rdistrib adj_outer cinner_outer ..
  define \<kappa> where "\<kappa> = cinner v (M *v v)"
  define \<mu> where "\<mu> = 1 - cinner (M *v u) v"
  have eq: "adj M' *v (M' *v v) = M' *v (adj M' *v v)" by (rule normal[OF K'(1) M'])
  have M'v: "M' *v v = (- 1) *s (M *v v)" unfolding M'w uv(3) by simp
  have l: "adj M' *v (M' *v v) = adj M *v (M *v v) - \<kappa> *s u"
    unfolding M'v matrix_vector_scale aM'w \<kappa>_def[symmetric] by simp
  have r: "M' *v (adj M' *v v) = v - cinner u (adj M *v v) *s v - M *v u + M *v (adj M *v v)"
    unfolding aM'w[of v] uv(2) M'w by (simp add: matrix_vector_mult_diff_distrib cinner_diff uv algebra_simps vec.scale_left_diff_distrib)
  have "cinner u (adj M *v v) = cinner (M *v u) v" using cinner_adj_left[of M v u] unfolding cinner_commute[of u "adj M *v v"] cinner_commute[of "M *v u" v] by simp
  hence a: "M *v u = \<mu> *s v + \<kappa> *s u"
    using eq unfolding l r normal[OF K(1) M] \<mu>_def by (simp add: algebra_simps vec.scale_left_diff_distrib)
  have \<mu>1: "\<mu> + cnj \<mu> = 1"
  proof -
    have "cinner (M *v u) v = cnj \<mu>" unfolding a cinner_plus cinner_scale_left uv by simp
    thus ?thesis unfolding \<mu>_def by simp
  qed
  have \<mu>0: "\<mu> \<noteq> 0" using \<mu>1 by auto
  have W: "M + mscale (- \<kappa>) (mscale 1 (mat 1)) = mscale \<mu> (mover K y u v)"
    by (rule mover_unique[OF K diagonal_add[OF M diagonal_one]]) (unfold matrix_vector_mult_add_rdistrib mscale_vector a, simp)
  have "v - (\<mu> *s v + \<kappa> *s u) + \<kappa> *s u = (1 - \<mu>) *s v" by (simp add: vec.scale_left_diff_distrib)
  hence W': "M' + mscale \<kappa> (mscale 1 (mat 1)) = mscale (1 - \<mu>) (mover K' y u v)"
    by (intro mover_unique[OF K' diagonal_add[OF M' diagonal_one]]) (unfold matrix_vector_mult_add_rdistrib mscale_vector M'w uv a, simp)
  have both: "\<mu> *s (mover K y u v *v w) + (1 - \<mu>) *s (mover K' y u v *v w) = cinner u w *s v" for w
  proof -
    have 1: "\<mu> *s (mover K y u v *v w) = M *v w - \<kappa> *s w" using arg_cong[OF W, of "\<lambda>B. B *v w"] unfolding matrix_vector_mult_add_rdistrib mscale_vector by simp
    have 2: "(1 - \<mu>) *s (mover K' y u v *v w) = M' *v w + \<kappa> *s w" using arg_cong[OF W', of "\<lambda>B. B *v w"] unfolding matrix_vector_mult_add_rdistrib mscale_vector by simp
    show ?thesis unfolding 1 2 using sum[of w] by simp
  qed
  define c where "c = (\<mu> - 1) / \<mu>"
  have c1: "1 - c = 1 / \<mu>" using \<mu>0 by (simp add: c_def field_simps)
  have "c \<noteq> 1" using c1 \<mu>0 by auto
  moreover have "c \<noteq> 0" using \<mu>1 by (auto simp: c_def)
  moreover have "mover K y u v *v w = c *s (mover K' y u v *v w) + ((1 - c) * cinner u w) *s v" for w
  proof -
    have "\<mu> *s (mover K y u v *v w) = (\<mu> - 1) *s (mover K' y u v *v w) + cinner u w *s v" using both[of w] by (simp add: algebra_simps vec.scale_left_diff_distrib)
    hence "(1 / \<mu>) *s (\<mu> *s (mover K y u v *v w)) = (1 / \<mu>) *s ((\<mu> - 1) *s (mover K' y u v *v w) + cinner u w *s v)" by simp
    moreover have "1 / \<mu> * \<mu> = 1" "1 / \<mu> * (\<mu> - 1) = c" using \<mu>0 by (simp_all add: c_def)
    ultimately show ?thesis unfolding c1 vec.scale_right_distrib vec.scale_scale by simp
  qed
  ultimately show ?thesis unfolding tied_def by blast
qed

end
