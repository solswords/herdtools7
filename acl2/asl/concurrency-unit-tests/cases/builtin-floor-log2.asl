func main() => integer
begin
    let input0 = 1;
    assert FloorLog2(input0) == 0;
    let input1 = 7;
    assert FloorLog2(input1) == 2;
    let input2 = 8;
    assert FloorLog2(input2) == 3;
    let input3 = 9;
    assert FloorLog2(input3) == 3;
    let input4 = 36893488147419103232;
    assert FloorLog2(input4) == 65;
    return 0;
end;
