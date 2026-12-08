type Signal of exception {payload: integer};
type Other of exception {payload: integer};

func main() => integer
begin
    var result: integer = 1;
    try
        result = 5;
        throw Other {payload = result};
        result = 99;
    catch
        when Signal => assert FALSE;
        otherwise => result = result + 2;
    end;
    assert result == 7;
    return result;
end;
