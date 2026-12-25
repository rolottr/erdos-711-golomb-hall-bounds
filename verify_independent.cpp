// Independent zero-dependency C++17 verifier for Erdős Problem #711 Hall-deficient windows.
// Computes exact (a mod k) directly from the decimal digit string of arbitrary-precision a
// (zero overflow, zero external libraries) and independently verifies |H| < |S| for every window.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

struct JsonVal {
    enum Type { J_NULL, J_INT, J_STR, J_ARR, J_OBJ } type = J_NULL;
    long long iv = 0;
    std::string sv;
    std::vector<JsonVal> av;
    std::map<std::string, JsonVal> ov;
};

struct JsonParser {
    const std::string &s;
    size_t pos = 0;
    void skip_ws() {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\n' || s[pos] == '\r' || s[pos] == '\t')) ++pos;
    }
    std::string parse_str() {
        skip_ws();
        if (pos >= s.size() || s[pos] != '"') { std::cerr << "JSON str error\n"; std::exit(2); }
        ++pos;
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') { ++pos; if (pos < s.size()) out.push_back(s[pos++]); }
            else out.push_back(s[pos++]);
        }
        ++pos;
        return out;
    }
    JsonVal parse() {
        skip_ws();
        char c = s[pos];
        if (c == '"') { JsonVal v; v.type = JsonVal::J_STR; v.sv = parse_str(); return v; }
        if (c == '[') {
            ++pos; JsonVal v; v.type = JsonVal::J_ARR; skip_ws();
            if (s[pos] == ']') { ++pos; return v; }
            while (true) {
                v.av.push_back(parse()); skip_ws();
                if (s[pos] == ',') { ++pos; continue; }
                if (s[pos] == ']') { ++pos; break; }
                std::cerr << "JSON arr error\n"; std::exit(2);
            }
            return v;
        }
        if (c == '{') {
            ++pos; JsonVal v; v.type = JsonVal::J_OBJ; skip_ws();
            if (s[pos] == '}') { ++pos; return v; }
            while (true) {
                std::string k = parse_str(); skip_ws();
                if (s[pos] != ':') { std::cerr << "JSON obj error\n"; std::exit(2); }
                ++pos; v.ov[k] = parse(); skip_ws();
                if (s[pos] == ',') { ++pos; continue; }
                if (s[pos] == '}') { ++pos; break; }
                std::cerr << "JSON obj end error\n"; std::exit(2);
            }
            return v;
        }
        size_t start = pos;
        if (s[pos] == '-') ++pos;
        while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') ++pos;
        JsonVal v; v.type = JsonVal::J_INT; v.iv = std::stoll(s.substr(start, pos - start));
        return v;
    }
};

static long long decimal_mod(const std::string &dec, long long k) {
    long long rem = 0;
    for (char c : dec) {
        if (c < '0' || c > '9') { std::cerr << "VIOLATION: non-digit in a\n"; std::exit(10); }
        rem = (rem * 10 + (c - '0')) % k;
    }
    return rem;
}

int main(int argc, char **argv) {
    std::string data_dir = (argc > 1) ? argv[1] : "data";
    std::ifstream in(data_dir + "/witnesses.json");
    if (!in) { std::cerr << "Cannot open witnesses.json\n"; return 2; }
    std::ostringstream ss; ss << in.rdbuf();
    std::string text = ss.str();
    JsonVal root = JsonParser{text, 0}.parse();

    const auto &witnesses = root.ov.at("witnesses").av;
    for (const auto &w : witnesses) {
        std::string label = w.ov.at("label").sv;
        long long n = w.ov.at("n").iv;
        long long t = w.ov.at("t").iv;
        long long mlb = w.ov.at("M_lower_bound").iv;
        std::string a_str = w.ov.at("a").sv;
        if (mlb != t + 2 || a_str.empty() || a_str == "0") {
            std::cerr << "VIOLATION: bad metadata in " << label << "\n"; return 10;
        }
        std::set<long long> S_set;
        for (const auto &x : w.ov.at("S").av) {
            if (x.iv < 1 || x.iv > n || !S_set.insert(x.iv).second) {
                std::cerr << "VIOLATION: invalid S element in " << label << "\n"; return 10;
            }
        }
        std::set<long long> H_comp;
        for (long long k : S_set) {
            long long rem = decimal_mod(a_str, k);
            long long j = (rem == 0) ? 0 : (k - rem);
            for (; j < t; j += k) H_comp.insert(j);
        }
        if (H_comp.size() >= S_set.size()) {
            std::cerr << "VIOLATION: Hall deficiency failed in " << label
                      << " |H|=" << H_comp.size() << " >= |S|=" << S_set.size() << "\n";
            return 10;
        }
        std::vector<long long> H_rec;
        for (const auto &x : w.ov.at("H").av) H_rec.push_back(x.iv);
        std::vector<long long> H_vec(H_comp.begin(), H_comp.end());
        if (H_vec != H_rec) {
            std::cerr << "VIOLATION: H mismatch in " << label << "\n"; return 10;
        }
        std::cout << "[C++ OK] " << label << " n=" << n << " t=" << t
                  << " => M(n)>=" << mlb << " |S|=" << S_set.size() << ">|H|=" << H_vec.size() << "\n";
    }
    std::cout << "CPP_VERDICT: ALL_CHECKS_PASSED verified_witnesses=" << witnesses.size() << "\n";
    return 0;
}
