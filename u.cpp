/*
===============================================================
🎯 Hacktoberfest 2025 — Algorithm Collection Repository
🧩 Program: 2-SAT Solver using Tarjan's SCC Algorithm
📂 Category: Medium / Graph Algorithms
💻 Language: C++
🧠 Concept:
    - Solves Boolean satisfiability for 2-CNF formulas.
    - Uses implication graph + Tarjan’s Strongly Connected Components.
🔍 Input: Number of variables (n) and clauses (m), followed by m pairs (a, b) for (a ∨ b)
⚙️ Output: Whether formula is SATISFIABLE, and one valid assignment.
🧾 Example:
    Input:
        2 2
        1 2
        -1 2
    Output:
        SATISFIABLE
        x1 = TRUE
        x2 = TRUE
🧮 Compilation:
    g++ -std=c++17 -O2 -Wall 2sat_solver.cpp -o 2sat_solver
🚀 Run:
    ./2sat_solver
===============================================================
*/

#include <bits/stdc++.h>
using namespace std;

// --------------------------------------------------------------
// TwoSAT structure using Tarjan’s SCC Algorithm
// --------------------------------------------------------------
struct TwoSAT {
    int n;                                      // Number of variables
    vector<vector<int>> g;                      // Implication graph
    vector<int> idx, low, comp, stk;
    vector<bool> onStack;
    int dfsTime = 0, compCount = 0;
    vector<int> assignment;

    TwoSAT(int N = 0) { init(N); }

    void init(int N) {
        n = N;
        g.assign(2 * n, {});
        idx.assign(2 * n, -1);
        low.assign(2 * n, 0);
        comp.assign(2 * n, -1);
        onStack.assign(2 * n, false);
        dfsTime = compCount = 0;
        stk.clear();
    }

    // Map literal ±i → graph index
    int varIndex(int x) { return (x > 0 ? x - 1 : n - x - 1); }

    // Add implication u → v
    void addImp(int u, int v) { g[u].push_back(v); }

    // Add clause (a ∨ b)
    // Each literal: +i = x_i, -i = ¬x_i
    void addClause(int a, int b) {
        int A = abs(a) - 1, B = abs(b) - 1;
        int a_true = (a > 0 ? A : A + n);
        int a_false = (a > 0 ? A + n : A);
        int b_true = (b > 0 ? B : B + n);
        int b_false = (b > 0 ? B + n : B);
        // (a ∨ b) ⇒ (¬a → b) and (¬b → a)
        addImp(a_false, b_true);
        addImp(b_false, a_true);
    }

    // Tarjan's DFS for SCCs
    void tarjanDFS(int v) {
        idx[v] = low[v] = dfsTime++;
        stk.push_back(v);
        onStack[v] = true;

        for (int to : g[v]) {
            if (idx[to] == -1) {
                tarjanDFS(to);
                low[v] = min(low[v], low[to]);
            } else if (onStack[to]) {
                low[v] = min(low[v], idx[to]);
            }
        }

        if (low[v] == idx[v]) {
            while (true) {
                int u = stk.back(); stk.pop_back();
                onStack[u] = false;
                comp[u] = compCount;
                if (u == v) break;
            }
            compCount++;
        }
    }

    // Solve the 2-SAT problem
    bool satisfiable() {
        int N = 2 * n;
        for (int i = 0; i < N; ++i)
            if (idx[i] == -1)
                tarjanDFS(i);

        assignment.assign(n, 0);
        for (int i = 0; i < n; ++i) {
            if (comp[i] == comp[i + n]) return false; // UNSAT
            assignment[i] = (comp[i] > comp[i + n]);
        }
        return true;
    }

    vector<int> getAssignment() { return assignment; }
};

// --------------------------------------------------------------
// Run & Verify Test Case
// --------------------------------------------------------------
void runTestCase(const string& title, const vector<pair<int, int>>& clauses, int numVars) {
    cout << "\n🧪 Test Case: " << title << "\n";
    cout << string(title.length() + 12, '=') << "\n";

    TwoSAT solver(numVars);

    cout << "Clauses:\n";
    for (auto [a, b] : clauses) {
        solver.addClause(a, b);
        cout << "(" << a << " ∨ " << b << ")\n";
    }

    if (!solver.satisfiable()) {
        cout << "❌ Result: UNSATISFIABLE\n";
    } else {
        cout << "✅ Result: SATISFIABLE\n";
        auto ans = solver.getAssignment();
        for (int i = 0; i < numVars; ++i)
            cout << "x" << (i + 1) << " = " << (ans[i] ? "TRUE" : "FALSE") << "\n";

        // Verification step
        bool valid = true;
        for (auto [a, b] : clauses) {
            int va = abs(a) - 1, vb = abs(b) - 1;
            bool valA = (a > 0) ? ans[va] : !ans[va];
            bool valB = (b > 0) ? ans[vb] : !ans[vb];
            if (!(valA || valB)) {
                valid = false;
                cout << "⚠️ Clause (" << a << " ∨ " << b << ") is not satisfied!\n";
                break;
            }
        }
        if (valid) cout << "🟢 Verification: All clauses satisfied!\n";
    }
}

// --------------------------------------------------------------
// Main Function with Demo + Interactive Mode
// --------------------------------------------------------------
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    try {
        cout << "🎯 Hacktoberfest 2025 | 2-SAT Problem Solver (Tarjan's SCC)\n";
        cout << "=============================================================\n";

        // Predefined test cases
        runTestCase("Simple Satisfiable", {{1, 2}, {-1, 2}}, 2);
        runTestCase("Unsatisfiable Formula", {{1, 1}, {-1, -1}}, 1);
        runTestCase("Complex Satisfiable", {{1, 2}, {-1, 3}, {2, -3}, {-2, 3}}, 3);
        runTestCase("Implication Chain", {{-1, 2}, {-2, 3}, {-3, 4}}, 4);

        // Interactive section
        cout << "\n👩‍💻 Interactive Mode:\n";
        cout << "=====================\n";
        cout << "Enter number of variables (n) and clauses (m): ";
        int n, m;
        if (!(cin >> n >> m)) return 0;

        vector<pair<int, int>> userClauses;
        cout << "Enter " << m << " clauses (a b) representing (a ∨ b):\n";
        cout << "Use positive for x_i, negative for ¬x_i.\n";

        for (int i = 0; i < m; ++i) {
            int a, b;
            cin >> a >> b;
            userClauses.emplace_back(a, b);
        }

        runTestCase("User Input Formula", userClauses, n);
        cout << "\n🎉 Done! Thank you for contributing to Hacktoberfest 2025 🚀\n";

    } catch (const exception& e) {
        cerr << "⚠️ Error: " << e.what() << '\n';
        return 1;
    }

    return 0;
}
