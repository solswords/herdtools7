type Signal of exception {payload: integer};

func main() => integer
begin
    try
        let result = 7;
        return result;
    catch
        when Signal => return 91;
        otherwise => return 92;
    end;
end;
