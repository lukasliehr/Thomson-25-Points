#pragma once
#include "../cells/graph.h"
#include <set>
#include <map>
#include <stdexcept>
// Join reference triangles across the designated flat diagonals.
inline bool assemble_flat(const Graph &g,const std::set<int>& weak,std::set<int>& targets){
  int label[F]; for(int f=0;f<F;f++)label[f]=f;
  bool adjacent[F][E]{};
  for(int f=0;f<F;f++)for(int e:g.face[f].e)adjacent[f][e]=true;
  for(int e:weak){
     if(e<0||e>=E)return false;
     vector<int> sides;
     for(int f=0;f<F;f++)if(adjacent[f][e])sides.push_back(label[f]);
     if(sides.size()!=2)return false;
     for(int f=0;f<F;f++)if(label[f]==sides[0])label[f]=sides[1];
  }
  std::map<int,std::set<int>> sets;
  for(int f=0;f<F;f++)for(int i:g.face[f].i)sets[label[f]].insert(i);
  targets=weak;
  for(const auto &[idx,v]:sets)for(int e=0;e<NE;e++){
     auto p=g.other[e];if(v.count(p.i)&&v.count(p.j))targets.insert(E+e);
  }
  return !targets.empty();
}
