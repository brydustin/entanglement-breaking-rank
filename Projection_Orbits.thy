theory Projection_Orbits
  imports Rotated_Projections
begin

section \<open>Systems spanned by products of orbit vectors\<close>

text \<open>Let $e$ be the projection onto a unit vector $v$, and let $u_0=v$ and $u_{i+1}$ be a nonzero multiple of $Wu_i$. For the
channel with Kraus operators $W^*e$ and $W^*(I-e)$ the system $S_k$ is spanned by $I$ and the operators $u_iu_j^*$ with
$(i,j)\in E_k$. The index sets $E_k$ depend only on the set of $i$ with $\langle v,u_i\rangle\neq0$, which is given by a list of
truth values.\<close>

definition next_edges :: "bool list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list" where
  "next_edges m E = remdups ((0, 0) # concat (map (\<lambda>(i, j). (Suc i, Suc j) #
    (if m ! Suc i then [(0, Suc j)] else []) @ (if m ! Suc j then [(Suc i, 0)] else [])) E))"

fun edges :: "bool list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "edges m 0 = []"
| "edges m (Suc k) = next_edges m (edges m k)"

lemma edges_Suc: "(a, b) \<in> set (edges m (Suc k)) \<longleftrightarrow> (a, b) = (0, 0) \<or>
    (\<exists>i j. (i, j) \<in> set (edges m k) \<and> ((a, b) = (Suc i, Suc j) \<or> m ! Suc i \<and> (a, b) = (0, Suc j) \<or> m ! Suc j \<and> (a, b) = (Suc i, 0)))"
  unfolding edges.simps next_edges_def by (auto split: if_splits)

lemma edges_bound: "(i, j) \<in> set (edges m k) \<Longrightarrow> i < k \<and> j < k"
proof (induction k arbitrary: i j)
  case (Suc k) thus ?case unfolding edges_Suc by blast
qed simp

definition orbit_space :: "(nat \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> (nat \<times> nat) set \<Rightarrow> (complex ^ 'd ^ 'd) set" where
  "orbit_space u E = mspace.span (insert (mat 1) {outer (u i) (u j) |i j. (i, j) \<in> E})"

lemma orbit_space_one: "mat 1 \<in> orbit_space u E"
  unfolding orbit_space_def by (rule mspace.span_base) simp

lemma orbit_space_outer: "(i, j) \<in> E \<Longrightarrow> outer (u i) (u j) \<in> orbit_space u E"
  unfolding orbit_space_def by (rule mspace.span_base) blast

lemma subspace_orbit_space: "mspace.subspace (orbit_space u E)"
  unfolding orbit_space_def by (rule mspace.subspace_span)

lemma outer_scales: "outer (a *s x) y = mscale a (outer x y)" "outer x (a *s y) = mscale (cnj a) (outer x y)"
  for x y :: "complex ^ 'd::finite"
  by (simp_all add: outer_def vec_eq_iff mult_ac)

lemma outer_sums: "outer (x + z) y = outer x y + outer z y" "outer y (x + z) = outer y x + outer y z"
  for x y z :: "complex ^ 'd::finite"
  by (simp_all add: outer_def vec_eq_iff algebra_simps)

theorem orbit_system:
  fixes W :: "complex ^ 'd::finite ^ 'd"
  assumes W: "W ** adj W = mat 1" and v: "cinner v v = 1" and u0: "u 0 = v"
    and step: "\<And>i. Suc i < n \<Longrightarrow> \<exists>c. c \<noteq> 0 \<and> u (Suc i) = c *s (W *v u i)"
    and m: "\<And>i. i < n \<Longrightarrow> m ! i \<longleftrightarrow> cinner v (u i) \<noteq> 0"
  shows "k \<le> n \<Longrightarrow> power_system (cut_then_rotate W (outer v v)) k = orbit_space u (set (edges m k))"
proof (induction k)
  case 0 show ?case by (simp add: orbit_space_def)
next
  case (Suc k)
  let ?A = "cut_then_rotate W (outer v v)" and ?E = "set (edges m k)" and ?G = "\<lambda>k. insert (mat 1) {outer (u i) (u j) |i j. (i, j) \<in> set (edges m k)}"
  define e where "e = outer v v"
  define f where "f b = (if b then e else mat 1 - e)" for b
  have e: "adj e = e" "e ** e = e" using v by (simp_all add: e_def adj_outer outer_mult_outer vec_eq_iff)
  have fa: "adj (f b) = f b" for b by (simp add: f_def e(1) adj_minus)
  have corner: "adj (?A b) ** X ** ?A c = f b ** (W ** X ** adj W) ** f c" for b c X
    unfolding cut_then_rotate_def e_def[symmetric] f_def[symmetric] adj_mult fa adj_adj by (simp only: matrix_mul_assoc)
  have IH: "power_system ?A k = mspace.span (?G k)" using Suc by (simp add: orbit_space_def)
  define P where "P = power_system ?A (Suc k)"
  have Ps: "mspace.subspace P" unfolding P_def by (rule subspace_power_system)
  have P: "P = mspace.span {adj (?A i) ** X ** ?A j |i j X. X \<in> ?G k}" unfolding P_def by (rule power_system_Suc_generated[OF IH])
  define T where "T = orbit_space u (set (edges m (Suc k)))"
  have Ts: "mspace.subspace T" unfolding T_def by (rule subspace_orbit_space)
  have in_T: "outer (u a) (u b) \<in> T" if "(a, b) \<in> set (edges m (Suc k))" for a b unfolding T_def by (rule orbit_space_outer[OF that])
  have one: "W ** mat 1 ** adj W = mat 1" using W by simp
  have e0: "outer (u 0) (u 0) = e" by (simp add: u0 e_def)
  have left: "e ** outer p q = mscale (cinner v p) (outer v q)" and right: "outer p q ** e = mscale (cinner q v) (outer p v)" for p q
    by (simp_all add: e_def outer_mult_outer)
  have next_outer: "\<exists>c. c \<noteq> 0 \<and> W ** outer (u i) (u j) ** adj W = mscale c (outer (u (Suc i)) (u (Suc j)))" if ij: "(i, j) \<in> ?E" for i j
  proof -
    have l: "Suc i < n" "Suc j < n" using edges_bound[OF ij] Suc(2) by linarith+
    obtain a b where a: "a \<noteq> 0" "u (Suc i) = a *s (W *v u i)" and b: "b \<noteq> 0" "u (Suc j) = b *s (W *v u j)" using step[OF l(1)] step[OF l(2)] by blast
    have "outer x y ** adj W = outer x (W *v y)" for x y
      using arg_cong[OF matrix_outer[of W y x], of adj] by (simp add: adj_mult adj_outer)
    hence "W ** outer (u i) (u j) ** adj W = outer (W *v u i) (W *v u j)" by (simp add: matrix_outer)
    also have "\<dots> = mscale (1 / (a * cnj b)) (outer (u (Suc i)) (u (Suc j)))" unfolding a(2) b(2) outer_scales using a(1) b(1) by (simp add: vec_eq_iff)
    finally show ?thesis using a(1) b(1) by (intro exI[of _ "1 / (a * cnj b)"]) simp
  qed
  have "P = T"
  proof
    have four: "f b ** Y ** f c \<in> T" if "Y \<in> T" "e ** Y \<in> T" "Y ** e \<in> T" "e ** Y ** e \<in> T" for b c Y
    proof -
      have "f b ** Y ** f c = (if b then (if c then e ** Y ** e else e ** Y - e ** Y ** e) else (if c then Y ** e - e ** Y ** e else Y - e ** Y - Y ** e + e ** Y ** e))"
        unfolding f_def by (simp add: mult_diff)
      thus ?thesis using that mspace.subspace_diff[OF Ts] mspace.subspace_add[OF Ts] by (auto split: if_splits)
    qed
    have "adj (?A b) ** X ** ?A c \<in> T" if X: "X \<in> ?G k" for b c X
    proof (cases "X = mat 1")
      case True
      have eT: "e \<in> T" using in_T[of 0 0] e0 by (simp add: edges_Suc del: edges.simps)
      have oneT: "mat 1 \<in> T" unfolding T_def by (rule orbit_space_one)
      show ?thesis unfolding corner True one
        by (rule four) (simp_all only: matrix_mul_lid matrix_mul_rid e(2) eT oneT)
    next
      case False
      then obtain i j where ij: "X = outer (u i) (u j)" "(i, j) \<in> ?E" using X by blast
      obtain c0 where c0: "W ** X ** adj W = mscale c0 (outer (u (Suc i)) (u (Suc j)))" using next_outer[OF ij(2)] ij(1) by blast
      have l: "Suc i < n" "Suc j < n" using edges_bound[OF ij(2)] Suc(2) by linarith+
      let ?p = "u (Suc i)" and ?q = "u (Suc j)"
      have cc: "cinner ?q v = cnj (cinner v ?q)" by (rule cinner_commute)
      have 1: "outer ?p ?q \<in> T" using ij(2) by (intro in_T) (auto simp only: edges_Suc)
      have 2: "mscale (cinner v ?p) (outer v ?q) \<in> T"
      proof (cases "cinner v ?p = 0")
        case True thus ?thesis using mspace.subspace_0[OF Ts] by (simp add: vec_eq_iff[symmetric] zero_vec_def)
      next
        case False
        hence "(0, Suc j) \<in> set (edges m (Suc k))" using ij(2) m[OF l(1)] unfolding edges_Suc by blast
        thus ?thesis using in_T[of 0 "Suc j"] u0 by (intro mspace.subspace_scale[OF Ts]) simp
      qed
      have 3: "mscale (cinner ?q v) (outer ?p v) \<in> T"
      proof (cases "cinner v ?q = 0")
        case True thus ?thesis using mspace.subspace_0[OF Ts] unfolding cc by (simp add: vec_eq_iff[symmetric] zero_vec_def)
      next
        case False
        hence "(Suc i, 0) \<in> set (edges m (Suc k))" using ij(2) m[OF l(2)] unfolding edges_Suc by blast
        thus ?thesis using in_T[of "Suc i" 0] u0 by (intro mspace.subspace_scale[OF Ts]) simp
      qed
      have 4: "e ** outer ?p ?q ** e \<in> T"
      proof -
        have "e ** outer ?p ?q ** e = mscale (cinner v ?p) (mscale (cinner ?q v) e)" unfolding left mult_mscale right by (simp add: e_def)
        moreover have "e \<in> T" using in_T[of 0 0] e0 by (simp add: edges_Suc del: edges.simps)
        ultimately show ?thesis using mspace.subspace_scale[OF Ts] by simp
      qed
      have "f b ** outer ?p ?q ** f c \<in> T" using 1 2 3 4 by (intro four) (simp_all only: left right)
      thus ?thesis unfolding corner c0 mult_mscale by (rule mspace.subspace_scale[OF Ts])
    qed
    thus "P \<subseteq> T" unfolding P by (intro mspace.span_minimal[OF _ Ts]) blast
  next
    have in_P: "f b ** (W ** X ** adj W) ** f c \<in> P" if "X \<in> ?G k" for b c X
      unfolding corner[symmetric] P by (rule mspace.span_base) (use that in blast)
    have sum: "Y \<in> P \<and> e ** Y \<in> P \<and> Y ** e \<in> P \<and> e ** Y ** e \<in> P" if Y: "\<And>b c. f b ** Y ** f c \<in> P" for Y
    proof -
      have 4: "e ** Y ** e \<in> P" using Y[of True True] by (simp add: f_def)
      have "f True ** Y ** f True + f True ** Y ** f False = e ** Y" "f True ** Y ** f True + f False ** Y ** f True = Y ** e"
        "f True ** Y ** f True + f True ** Y ** f False + (f False ** Y ** f True + f False ** Y ** f False) = Y" by (simp_all add: f_def mult_diff)
      thus ?thesis using 4 mspace.subspace_add[OF Ps] Y by metis
    qed
    have one_P: "mat 1 \<in> P" "e \<in> P" using sum[of "mat 1"] in_P[of "mat 1", unfolded one] by simp_all
    have gen: "outer (u a) (u b) \<in> P" if ab: "(a, b) \<in> set (edges m (Suc k))" for a b
    proof (cases "(a, b) = (0, 0)")
      case True thus ?thesis using one_P e0 by simp
    next
      case False
      then obtain i j where ij: "(i, j) \<in> ?E" "(a, b) = (Suc i, Suc j) \<or> m ! Suc i \<and> (a, b) = (0, Suc j) \<or> m ! Suc j \<and> (a, b) = (Suc i, 0)"
        using ab unfolding edges_Suc by blast
      have l: "Suc i < n" "Suc j < n" using edges_bound[OF ij(1)] Suc(2) by linarith+
      let ?p = "u (Suc i)" and ?q = "u (Suc j)"
      obtain c0 where c0: "c0 \<noteq> 0" "W ** outer (u i) (u j) ** adj W = mscale c0 (outer ?p ?q)" using next_outer[OF ij(1)] by blast
      have un: "Z \<in> P" if "mscale c Z \<in> P" "c \<noteq> 0" for c Z
      proof -
        have "mscale (1 / c) (mscale c Z) \<in> P" by (rule mspace.subspace_scale[OF Ps that(1)])
        thus ?thesis using that(2) by (simp add: vec_eq_iff[symmetric])
      qed
      have "f b ** outer ?p ?q ** f c \<in> P" for b c
      proof (rule un[OF _ c0(1)])
        have "outer (u i) (u j) \<in> ?G k" using ij(1) by blast
        from in_P[OF this, of b c] show "mscale c0 (f b ** outer ?p ?q ** f c) \<in> P" unfolding c0(2) mult_mscale .
      qed
      from sum[OF this] have s: "outer ?p ?q \<in> P" "mscale (cinner v ?p) (outer v ?q) \<in> P" "mscale (cinner ?q v) (outer ?p v) \<in> P" unfolding left right by blast+
      have "cinner ?q v = cnj (cinner v ?q)" by (rule cinner_commute)
      thus ?thesis using ij(2) s un m[OF l(1)] m[OF l(2)] u0 by auto
    qed
    show "T \<subseteq> P" unfolding T_def orbit_space_def by (intro mspace.span_minimal[OF _ Ps]) (use one_P gen in blast)
  qed
  thus ?case by (simp only: P_def T_def)
qed

text \<open>Two sequences of vectors with the same index set span the same space if each vector of one sequence is a combination of
vectors $u_a$ of the other sequence whose indices occur with the same partners.\<close>

lemma orbit_space_subset:
  fixes u w :: "nat \<Rightarrow> complex ^ 'd::finite"
  assumes sym: "\<And>i j. (i, j) \<in> E \<Longrightarrow> (j, i) \<in> E"
    and comb: "\<And>i j. (i, j) \<in> E \<Longrightarrow> w i \<in> vec.span (u ` {a. \<forall>j. (i, j) \<in> E \<longrightarrow> (a, j) \<in> E})"
  shows "orbit_space w E \<subseteq> orbit_space u E"
proof -
  let ?T = "orbit_space u E"
  note Ts = subspace_orbit_space[of u E]
  have ext: "outer x y \<in> ?T" if "x \<in> vec.span X" "\<And>x. x \<in> X \<Longrightarrow> outer x y \<in> ?T" for x y X
  proof -
    have "vec.span X \<subseteq> {x. outer x y \<in> ?T}"
    proof (rule vec.span_minimal)
      show "X \<subseteq> {x. outer x y \<in> ?T}" using that(2) by blast
      have "outer 0 y = 0" by (simp add: outer_def vec_eq_iff)
      thus "vec.subspace {x. outer x y \<in> ?T}" using mspace.subspace_0[OF Ts] mspace.subspace_add[OF Ts] mspace.subspace_scale[OF Ts]
        by (simp add: vec.subspace_def outer_sums outer_scales)
    qed
    thus ?thesis using that(1) by blast
  qed
  have flip: "outer y x \<in> ?T" if "outer x y \<in> ?T" for x y
  proof -
    have "adj Z \<in> ?T" if "Z \<in> ?T" for Z
      unfolding orbit_space_def
    proof (rule map_into_span[where f = adj and g = cnj, OF _ _ that[unfolded orbit_space_def]])
      fix Y assume "Y \<in> insert (mat 1) {outer (u i) (u j) |i j. (i, j) \<in> E}"
      then consider "Y = mat 1" | i j where "Y = outer (u i) (u j)" "(i, j) \<in> E" by blast
      hence "adj Y \<in> insert (mat 1) {outer (u i) (u j) |i j. (i, j) \<in> E}"
      proof cases
        case 2 thus ?thesis using sym[OF 2(2)] unfolding 2(1) adj_outer by blast
      qed simp
      thus "adj Y \<in> mspace.span (insert (mat 1) {outer (u i) (u j) |i j. (i, j) \<in> E})" by (rule mspace.span_base)
    qed (simp_all add: adj_add mult_mscale)
    from this[OF that] show ?thesis by (simp add: adj_outer)
  qed
  have half: "outer (w i) (u b) \<in> ?T" if ib: "(i, b) \<in> E" for i b
    by (rule ext[OF comb[OF ib]]) (use ib in \<open>auto intro: orbit_space_outer\<close>)
  have "outer (w i) (w j) \<in> ?T" if ij: "(i, j) \<in> E" for i j
  proof (rule flip, rule ext[OF comb[OF sym[OF ij]]])
    fix x assume "x \<in> u ` {a. \<forall>i. (j, i) \<in> E \<longrightarrow> (a, i) \<in> E}"
    then obtain a where a: "x = u a" "(a, i) \<in> E" using sym[OF ij] by blast
    show "outer x (w i) \<in> ?T" unfolding a(1) by (rule flip[OF half[OF sym[OF a(2)]]])
  qed
  thus ?thesis unfolding orbit_space_def[of w] by (intro mspace.span_minimal[OF _ Ts]) (use orbit_space_one[of u E] in blast)
qed

end
